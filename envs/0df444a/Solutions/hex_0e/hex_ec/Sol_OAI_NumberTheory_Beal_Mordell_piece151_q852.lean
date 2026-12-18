-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece151_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:45.617345+00:00
-- url     : https://prove2.me/submissions/7f301867-cc72-44d1-b923-b3c5280e576c

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Theorems.hex_f1.hex_aa.Thm_OAI_NumberTheory_Beal_Mordell_Check_fast_eq_q852
import Theorems.hex_5d.hex_75.Thm_OAI_NumberTheory_Beal_Mordell_Check_sound_q852

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Certificate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certificate

Kernel-checked proof of the finite exclusion. Each large integer literal
below is a tape of witness data for a piece of the search. We rely on Lean
kernel reduction on naturals. Each piece certifies that the optimized
checker returned exactly 1 (success) on its interval and tape: this proof
of equality is just reflexivity.

The Python in the comment is for reproducibility of the data; **not**
used by Lean and **not** needed to trust the proof.

### How the data was found (explanation only)

The checker proofs don't depend on any of this. To find a witness for a
form, exponent, and line information (if applicable), the idea is:

* Look for a projective root of the cubic mod T (respecting the line
  mod 3 when supplied). Use Newton lifting. For a simple starting value,
  use coordinates adapted to the Hessian, which should have rank one
  mod |z|: take a basis v,w with H(v) a unit and w in the kernel.
  One can then expect F(v+xw) to look quite linear mod |z|. If 3 divides
  z, divide out a 3 and use the line for any ambiguity.
* Take the lattice of vectors aligned with the root mod T (mod T/3 if
  divisible by 3). We choose a short vector in the lattice in a suitable
  metric via binary lattice reduction, and take the primitive part.
  This is to trade off good archimedean behavior against large gcd of
  F with T (still giving a good lower bound on the determinant).
* For a radial witness, use the same positive metric as in Reduction.
  For angular witnesses targeting L < H(t) ≤ U, seek vectors near each
  real projective root r. Heuristic: write x = h(r,p), y = det(p,r).
  By the bracket and syzygy,

      H(p) = (x² − z y²) / H(r),
      F(p)² = y² (3 x² + z y²)² / H(r)³.

  Near r, dividing the left side of the angular test inequality by
  2 H(p)² gives approximately

      (T² x² + 9 U L² y²) / H(r).

  Thus a natural metric for the shortest-vector call. Limit the band
  width by trial and error, to have the checks pass.
-/

/-
Python 3.10+. Prints the section between BEGIN/END markers below.

from math import gcd, isqrt

TOP = 93750000000
DIRS = ((1,0), (0,1), (1,1), (1,-1))
BIAS = 2**19

def add(p, n, q):
    return p[0] + n*q[0], p[1] + n*q[1]

def det(p, q):
    return p[0]*q[1] - p[1]*q[0]

def dehom(p):
    x, y = p
    n = gcd(x, y) * (-1 if x < 0 else 1)
    return x//n, y//n

def gauss(p, q, dot):
    # Shorten q by p; repeat until reduced.
    a, b, c = dot(p,p), dot(p,q), dot(q,q)
    for _ in range(1000):
        if a > c:
            a, c, p, q = c, a, q, p
        if 2*abs(b) <= a:
            return p, q
        k = (2*b + a) // (2*a)
        q = add(q, -k, p)
        c += k*(k*a - 2*b)
        b -= k*a
    raise ValueError("reduction")

def lattice(Z, F, dot, T, line):
    # Find F(v + Xw) = 0 mod T. Adapt the basis to make this easy.
    v = next((1,y) for y in range(Z) if gcd(Z, dot((1,y), (1,y))) == 1)
    k = dot(v,(0,1))*pow(dot(v,v), -1, Z) % Z
    w = add((0,1), -k, v)
    g = gcd(Z,3)
    # Interpolate F(v + Xw)/g. Then linear start and Newton lift.
    a, d = F(v)//g, F(w)//g
    plus, minus = F(add(v,1,w))//g, F(add(v,-1,w))//g
    b, c = (plus-minus)//2 - d, (plus+minus)//2 - a
    s = Z//g
    x = -a*pow(b, -1, s) % s
    if line and s % 3:
        x = next(t for t in range(x,3*s,s) if det(add(v,t,w), line) % 3 == 0)
        s *= 3
    while s < T//g:
        # All prime factors now present.
        s = gcd(s*s, T//g)
        deriv = b + x*(2*c + x*3*d)
        x = (x - (a+x*(b+x*(c+x*d)))*pow(deriv, -1, s)) % s
    return add(v,x,w), add((0,0),s,w)

def roots(a,b,c,d,z):
    # Integer approximations to real roots used to aim witnesses.
    D = 2**180
    if a == 0:
        yield (1,0)
        if z < 0:
            v = isqrt((9*c*c - 12*b*d)*D*D)
            yield (-3*c*D-v, 6*b*D)
            yield (-3*c*D+v, 6*b*D)
        return
    extrema = []
    if z < 0:
        v = isqrt((b*b - a*c)*D*D)
        extrema = [(-b*D-v)//a, (-b*D+v)//a]
    stop = (2 + 3*b + 3*abs(c) + abs(d))*D
    b,c,d = 3*b*D, 3*c*D**2, d*D**3
    up = True
    for lo,hi in zip([-stop]+extrema, extrema+[stop]):
        while hi-lo > 1:
            x = (lo+hi)//2
            if (d+x*(c+x*(b+x*a)) >= 0) == up:
                hi = x
            else:
                lo = x
        yield (hi,D)
        up = not up

def solve(tape, z, roots, F, dot, m, T, line):
    Z, weight = abs(z), z + abs(z)

    def metric(r,s,t):
        return lambda p,q: s*dot(p,r)*dot(q,r) + t*det(p,r)*det(q,r)

    radial_metric = dot if z < 0 else metric(roots[0], 1, z)
    p,q = gauss(*lattice(Z, F, dot, T, line), radial_metric)

    def stats(v):
        f,h = F(v), dot(v,v)
        k = 1 if line and det(v,line) % 3 == 0 else 3
        n = gcd(T,f)
        return f,h, n//gcd(n, 3*(k*h)**m), h**3 + weight*f*f

    def emit(b, vectors):
        tape.append((7,b))
        for x,y in vectors:
            n = max(x.bit_length()-1, y.bit_length())
            tape.extend([(6,n), (n+1,x), (n+1,y + 2**n)])

    def band(L,U):
        vs = []
        for r in roots:
            t,_ = gauss(p,q, metric(r, T*T, 9*U*L*L))
            v = dehom(t)
            f,h,M,S = stats(v)
            if 2*(L*L*U*f*f + T*T*S) >= (M*L*h)**2:
                return
            vs.append(v)
        if z < 0:
            r,s,t = vs
            if dot(r,s)*dot(s,t)*dot(t,r) > 0:
                return
        return vs

    v = dehom(p)
    f,h,M,S = stats(v)
    b = next(i for i in range(64,-1,-1)
             if S*(2**(3*i) + weight*T*T) < (Z*M*M)**3)
    emit(b, [v])
    while b < 64:
        for i in range(64,b,-1):
            vs = band(2**b, 2**i)
            if vs:
                emit(i, vs)
                b = i
                break
        else:
            raise ValueError("band")

def leaf(a,b,c,d,tape):
    # Mirrors 'form', 'sieve'. If no tape, just for chunk cost.
    if (b*c-a*d) % 2:
        return 2
    A,B,C = b*b-a*c, (b*c-a*d)//2, c*c-b*d
    z = B*B-A*C
    Z = abs(z)
    cost = 4
    if Z<2 or 3*A*A > 4*Z or 27*a**4 > 256*Z or gcd(A,B,C) != 1:
        return cost

    def F(p):
        x,y = p
        return a*x**3 + 3*x*y*(b*x+c*y) + d*y**3

    def dot(p,q):
        (x,y),(u,v) = p,q
        return A*x*u + B*(x*v+y*u) + C*y*v

    aims = None
    for m in range(5,84):
        T = Z**m
        if T*T*Z > 2**167:
            break
        cost += 5
        if Z % 3:
            lines = [None] if any(F(v)%9 in (T%9, -T%9) for v in DIRS) else []
        else:
            lines = [v for v in DIRS if F(v)%9 == 0 and dot(v,v)%3]
        for r in lines:
            cost += 9 if T.bit_length() > 60 else 25
            if tape is not None:
                if aims is None:
                    aims = list(roots(a,b,c,d,z))
                solve(tape, z, aims, F, dot, m, T, r)
    return cost

def digit_info(pref):
    if not pref:
        return 3750000000, 25, lambda a: a
    if len(pref)==1:
        a, = pref
        return 150000000, (a or 14), lambda b: b-(a==0)
    if len(pref)==2:
        a,b = pref
        return 300000, (445 if a else 2*b), lambda c: 222-(b*b-a*c) if a else c
    a,b,c = pref
    bound = 37169 if a else min(37169, 204*b*b)
    A = b*b-a*c

    def digit(d):
        t = b*c-a*d
        if 2*b*A-a*t < 0:
            return -1
        return max(-1, 4*bound + t*t - 4*A*(c*c-b*d))

    return 1, 8*bound+1, digit

def scan(left, right, tape, pref=(), key=0):
    # Mirrors 'search'. Emit tape and yield cost events.
    if len(pref)==4:
        yield key, leaf(*pref,tape)
        return
    w,n,digit = digit_info(pref)

    def lower(k):
        x,y = -BIAS, BIAS-1
        while y-x > 1:
            m = (x+y)//2
            if digit(m) < k:
                x = m
            else:
                y = m
        return y

    yield key, 8
    i = lower(min(n, max(0,(left-key)//w)))-1
    j = lower(min(n, (right-key+w-1)//w))
    if tape is not None:
        tape.extend([(20,i+BIAS), (20,j+BIAS)])
    for x in range(i+1,j):
        yield from scan(left, right, tape, pref+(x,), key+w*digit(x))

def chunks():
    left = cost = 0
    for key,c in scan(0, TOP, None):
        if cost+c > 3000 and key > left:
            yield left,key
            left,cost = key,0
        cost += c
    yield left,TOP

def join(i,j,depth=0):
    if i+1 == j:
        return f"piece{i}"
    m = (i+j)//2
    sep = ("\n" + "  "*(depth+2)) if j-i > 4 else " "
    return "(Chunk.join" + sep + join(i,m,depth+1) + sep + join(m,j,depth+1) + ")"

def generate():
    for i,(left,right) in enumerate(chunks()):
        tape = []
        for _ in scan(left, right, tape):
            pass
        n = 1
        for b,x in reversed(tape):
            n = n*2**b + x
        print(f"private theorem piece{i} : Chunk {left} {right} :=\n"
              f"  certify {hex(n)} (by inline_nat_rfl)\n")
    print("public theorem exclusion : Exclusion :=")
    print("  Chunk.all\n  " + join(0,i+1))

generate()

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

private theorem certify {l r : ℕ} (tape : ℕ) (h : Check.fast l r tape = 1) :
    Chunk l r := by
  rw [Check.fast_eq_q852] at h
  exact Check.sound_q852 ⟨tape, h.symm ▸ Nat.one_ne_zero⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem piece151_q852_oai : Chunk 3813746440 3814046436 :=
  certify 0x6e2c8897529799e720500ff053c50e5f6e584359d67c86a55a55595094dd14542c51ffa9c45dafb6246a05540b8b2225d4a5e679c7797718182eedc370ed6f2c0257f05746cdc44497e059b5adf2eec3eb2f23c182ddb8e51ba53ad49aed357638616b0024f76fe3b0f52dc4435540b683557ceb5bdc6df4ea0d1f8d7a2ef1c10d1f463360e444d52e488903246fb440bcbedb508bd4f022d955b0e67a9619eef12bbec739782fc7fcb022eb5f129b5048edda18141e5f50e959a0742fb0e39d980e22875082935a3732992d6b095c3e5985d514d51d8933db01f462e5db433da171ed10aaf57d252fd289d18cfe1fc9d35ce87bb480f693afe4f7617b034f7acd140ae5ee78a7154691e151a7f8738cfcec09f7f42f63873594038e79aad1b5ad342399566c8c4551ac61661aa968699aa2b4962a60749e097df73f1f36fb1ab433eb1f2dfa7205a16eec57b446a9177f8861df56b27ba2d005ba071819339d5c0c6ad0cfac7cb7e9c7d75a1d20c78bbbdb902c9ce1df0adefe54f1d1e2e6dd412d8115c231fc28a6372a5ea1d9a9e3ec885d7658fa605d6874831e2eef6e3e5ce0be1f6d23d664486057b16096c879e545639294bdb857997aa0bfc279492df6c55cb16d6ce40759df9a93f90b5c08e1dc9adfeb917dc7e460182729c0a8948d0c05537432466cb78eae860566369eb2f37eb60a347828aaecfb5609abf61cb355af45addf15ebc4441580544017ad4918327eae6dfd66369eb2f37eb60a34785e3999e9c13d6e63314c9f045c9bdfdbf0b00b4903891d394d7e51a4000d3ffffbdf973e01d842c52451d34062f6a5b62b06cc808639601d274687d5b5bc7a8dd24085d643a4e73df0dcd04a6816942a4b16e61f77b73c9025238f9a531062462d39204dd426b536f41b72ed5240f7fc7e6c5ea5ab1dfe2803e70ee2909500fc0c102616daf65d7f399b7a8a033470e995dbd254f1f1400c8f760cea74231fa081995220ac6c150b10c101a52bdcffb4347d6482058871d3b89d84c77105f34082d9f82bd5e03ba7e0818ba129aced159cd1b892c08a8b54a3db16ce527e04ac3a8ba7bb0f8de0c7240f9617565a236196e03bd6a5a984121f3d8ac70293df3f73ff3328720788b5ccc87ee09aff0405b970e5ccd9f18ce74f7aea815e8a6caf49fa71b8f6695f00d9ff1ae6eae9a5809138c68793237374fc061a20fc66e7cc1adaab067ae04a15c66c73f16536ec06acd2243c8616b761813cfa9c19a889878f41019609c10062abbddc1f946980a94df7615056834ed8d973d42dee5bb56dace781d5094de02beab3aaa71267e9c3360f4f8fe881a1991b2471b8c578071c0bd70db7aeb04d241c860594b355543e0169bb01809a5056c994cd6ac1f3a205bc66c2d010a59b6d99f419162e66cdcfe4638160fcffa29f4ebb06a5cc14ab8981b53898e0596c0288be6a2b5f0c549e8b43155c817a34cdd108a3360579439131fa01b78e05e51eb7433de899c3c3027d24bec186dc03247fcc1c4bbd516cd0a28fc0dcad54bca972b1776156f6edc0215276b819224d4199ceb5d38f688ba9b9f7c623b753e69b3bb43b381b4df5e5691da1a42ebb10531d87ac1e00a20592073f5d99d6b2d2a57f66fd26a72dcc70667ccc165ed42898d7428595674498eefdaf5a2a4a92058abafe72126bc346245e7648927a612380fa650365d491ded6fc0a960d32dce7de548ff8df12ccf7c845615de2100c5055a5947066c7ec51afe7d872faa04d9ba1f64254f5b6f2d6d1a52fd3730d21fe5814459799e656cd68d9e9ce1fdf93ebdd92d25812eab39f4a29b280187800297fff87fff5800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3813746440) (instOfNatNat (nat_lit 3813746440))) (@OfNat.ofNat Nat (nat_lit 3814046436) (instOfNatNat (nat_lit 3814046436))) (@OfNat.ofNat Nat (nat_lit 126576545127585180323732915367233380145806225132867686670201879051885416945632341844248050397806881119066747126232646341531142802317434602317997670761359059086829109257387387763440276820497783488817839607380227260282588113238538096900311916968208963855101471786991887119885455483803383873088314432097196380018421442345362275947146361168994126373932303667667733039602075596356407110658641077162673015616371412630883360675326248151980577293843866825965981539957648246360892220710796481674710356621604049934321340256977015419609870778629337279255626408114980337450183995660087163302524670514416562322556739121794014115635281163939434695754556506567760990211334370010142092325718703145801370127523804134846719455525554596483466604872512577548265937858437559968568475049173980522614991235498247341655551868867581577857347054224221036614509516253363654880653995316565211890384750019066843719266846585364777272563153104033739828877714872908128987940778346583656015088769597910558474010730420548385627934458380462929932958895005420188173744329456361604470337990586223676555270739589016124801899106437017219791264737292499966697504314974019276573022830646093491804726122026384784231322412834370034086367878367202041018718712708762286213794580588976329617905836549593208472357707198448990212300007671028322422745776107041086889924861411282759717252742928178638982837927008777555902648426583071124902968330477730684054065029685041334277736500993445574663156669676548752575530598295070597312149796956708096550867212356251844677365465293677322184052989515821953703679673831772407779210672571343642325781802947230436353518940809923007776841503919920031021083605149971466145744326948380615667680274948193286101736644595233740807979763938029945640316251068549390445468916385934070963514627382267668959242727063412981232564833282218298919783867351535007264567452656825489569675529766551582676390303482209812792063385056707627611934457461901268721592353340451310158543282481654485146291269982370279064098353632468050088942970011463605687922852079493538111056511511642989874723459209563268303284379948082922342841115430866979621930227230199013077396759530315570351807448217097590949059913389447894231666601333685972132343307979473758405920218839770893469201088854484029958151800795339512466174352023024071945274899266029448398367247094736748999321188946878490317435586428959748772969480967781266373681097108390602484080271698832622288184459673674635392582579154819722760502537931076119863781158085604682401982798183023701393128925122108775414243906389780599594198088506307964703787755728573147699108394765887942447697823659241631996219271908026552756402753938894862840510892605398089582596878243764552804693787411792361521384735294261183138941102913626555299974244397649347798338381966592557683478738035687988072893484492660113972610990526377751017899346683561634221604264941915140454704611347063352782267735299834542368709264048526085861669366402664983941650944351337129077475039456876331264102702459299061014942757119581983920599868267307380595710150554777478325379001617924582797459745140080242047227429033222602939677071000744333523566905621849724408656337647093833114535999065838179379052544) (instOfNatNat (nat_lit 126576545127585180323732915367233380145806225132867686670201879051885416945632341844248050397806881119066747126232646341531142802317434602317997670761359059086829109257387387763440276820497783488817839607380227260282588113238538096900311916968208963855101471786991887119885455483803383873088314432097196380018421442345362275947146361168994126373932303667667733039602075596356407110658641077162673015616371412630883360675326248151980577293843866825965981539957648246360892220710796481674710356621604049934321340256977015419609870778629337279255626408114980337450183995660087163302524670514416562322556739121794014115635281163939434695754556506567760990211334370010142092325718703145801370127523804134846719455525554596483466604872512577548265937858437559968568475049173980522614991235498247341655551868867581577857347054224221036614509516253363654880653995316565211890384750019066843719266846585364777272563153104033739828877714872908128987940778346583656015088769597910558474010730420548385627934458380462929932958895005420188173744329456361604470337990586223676555270739589016124801899106437017219791264737292499966697504314974019276573022830646093491804726122026384784231322412834370034086367878367202041018718712708762286213794580588976329617905836549593208472357707198448990212300007671028322422745776107041086889924861411282759717252742928178638982837927008777555902648426583071124902968330477730684054065029685041334277736500993445574663156669676548752575530598295070597312149796956708096550867212356251844677365465293677322184052989515821953703679673831772407779210672571343642325781802947230436353518940809923007776841503919920031021083605149971466145744326948380615667680274948193286101736644595233740807979763938029945640316251068549390445468916385934070963514627382267668959242727063412981232564833282218298919783867351535007264567452656825489569675529766551582676390303482209812792063385056707627611934457461901268721592353340451310158543282481654485146291269982370279064098353632468050088942970011463605687922852079493538111056511511642989874723459209563268303284379948082922342841115430866979621930227230199013077396759530315570351807448217097590949059913389447894231666601333685972132343307979473758405920218839770893469201088854484029958151800795339512466174352023024071945274899266029448398367247094736748999321188946878490317435586428959748772969480967781266373681097108390602484080271698832622288184459673674635392582579154819722760502537931076119863781158085604682401982798183023701393128925122108775414243906389780599594198088506307964703787755728573147699108394765887942447697823659241631996219271908026552756402753938894862840510892605398089582596878243764552804693787411792361521384735294261183138941102913626555299974244397649347798338381966592557683478738035687988072893484492660113972610990526377751017899346683561634221604264941915140454704611347063352782267735299834542368709264048526085861669366402664983941650944351337129077475039456876331264102702459299061014942757119581983920599868267307380595710150554777478325379001617924582797459745140080242047227429033222602939677071000744333523566905621849724408656337647093833114535999065838179379052544)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece151_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece151_q852_oai
