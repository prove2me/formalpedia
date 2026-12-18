-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece260_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:17.462493+00:00
-- url     : https://prove2.me/submissions/de3d2aaf-938e-45d0-bbe2-50f0878c495c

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
private theorem piece260_q852_oai : Chunk 7579436220 7580672908 :=
  certify 0x2573e3d8afb656fcec11c0583c3f51d7e7302a0429601736fa3f0e6aa1cb6d34b003283d035f637bfa13c92061c622bcae0a52e14114b014b5c5c979e91ecc9cf258111a03c448e0dbec632c9016c2fbab7c60e6fd32180d262207a2a3931e68fc9009368acc5b89ad5b328a01db5098f07ae538a00124015bf2b8b4f4b19c32ea4809c77d0343a044748491c000c98d5fcd9745a2b0a4812deb892b6c874a3074d2c054c0963b6d222ca5b8a4819faa5ed7da27b1a9bc490080b83fdfccf07c2eeb920592d079823024160a3324079d2ff13fe0bb618dba960647a0bdef7e324cea4c703c6b2a5b7cda3ee1f08a02575c677bb7e6afd991405a09e70b160177db506960410e9cd077549588256cb031260738361ff59f6689202e398187f90e5205fc0cb032c70717d96c7438cfb9200d087b239990f4687040d49038a5c22b70264b648046ffa19588c8e3b141036f731409a587b24c7f92071ce8e99657a883a7b524022e2b5109842f8f97e00fa36b251ca4d08eb25240cd11f0286b50f2f8c22480925bcae05d65dabf1d49022cf0e6d7f1707db9e59202aef63a0fe65bf0d41b2402aff5f1b182ede8604e481b754e6c6d16f47c8da4901ba7969f47560a751ae92060898b5f6eb1d832c4f240cf1fbe96586d3fc91b2481a9a8d9adfb9cbc8694501762a3c76f6e86292c89202bac4f6fccc45fb3994701cdc512bd988e93722da580632db3db68df58a1891c0843b5cb62f418d9e5da48131515805b8767ff7abc90200149ffffff1209e3bd163e65df80a215003556238267831c06c617ee2ae8a14680f8e041ca28f056d3c295b6c702514fa012a61b4e4dee381e8b1af756cd12eeb30c08007e7ffffc64917bf3ff1f8389989600a3bf670fa04623f03f4b024efc28dfe9b6bbdd9ce5804676aa14d8eb5ac610c0810e3967bd48e3160e248192d71549dccfdc2e94f2c0540e9076666e49b20c396069443d2f0eb0c683c124b01698991a072fa0821469203ad746fa9dc86fbcc5140d39389ab0c50d6b43d2960053d7933b4ef7950f49240626b4f2e9d037b2f9a7e680791ee5e3db7eb6ed0852c074a4207a18710f0ea28e03ad7653352549fe8a07240d2d00a3d1a873ea3a4a481478ff720e7af9feef4503ca241f883155742868920435f2983416a2282fc9cb0013dc38901db780a54b9202462ce193c1201a524301ad1a94654f1a104f18e580eb810a4a66225899af32c05829c8b2967bdd74fe6960380aa253c2e48247bf01f5a08c1ef902a36d7f25803b32a4af9739d2ebcc4901fb22da8899f9de2a6da5806de8f4b77f15aeb1024900940a845708efa8de5192061c9b14dee727da392d24088ebaa8a9d45cc332424811984125cbe8b45e64f4902aeb723447cf0be6b24920790ee477e82e56e0d0404e59914dd89afbf8868e042d524b4585414e8e51407fa54b7adab1d8dbb48e04f2bff03dfaf977dadb2406e00c213560fa1d9aeb9603939f2977605ce78ca1240abc47bd9f1ec2c512860619ba054f841f51390724011bf836bd0c7a3e3828e05047041906122eaf4d524080089800398001880014800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7579436220) (instOfNatNat (nat_lit 7579436220))) (@OfNat.ofNat Nat (nat_lit 7580672908) (instOfNatNat (nat_lit 7580672908))) (@OfNat.ofNat Nat (nat_lit 362079193148359216186381986143570584374492067183773284968594195531649238665415566360121663849100098673705936348485818694100797528121491108134515072060915426724562846078739244648057842726827565050264698493233072708768525782498180328752022188645384158477410598520520609473256623732420710078844139906336366286206439873933459965211041935807909065096054440739363485135614835149792513322585841978701340466190383891072064645125356102071780151963545838817969516027802664230202488971808696901709305600064002821438448063635053088009975647810800093143149242818732207539826088432551411303245692847636901814809782764948954981597905524771835158138768477702369544548019312137164825139152812956363835855203334318791968257240563976852524144580079550903131923212925801304296483769207669229766353304494643632274885741438448384425865000417169544183077655703955475063007299269998794270591260235323526063430088379596985099781366956261186943759322062905410752250870442714361400332270711155162991638144655762652049407754144636209600777756666884408205808994955145459075197161137863383734434818126804301617791545593174634315071509026275965525114111784448031850239384282181830356873406013179996397091608150395334370745592413981932055406759492037296922593328024855444313632181948459058070854815771590037450830131608819214593711020862885245138685092502340236098613570071977020527712764681680422312768734350863729218906992844207987762232826646420367670943894826808427489134380406744163250562444461456233655811030340927711777475802441191663287722102404975444072724578163511947086771388242582096317429349812678746479203452642923111808156571644787636979316155614381781966157266569602786249314603850871302315353364247985250051366748125369567677628765154183367045102113860193158490653292140846966759193129515155785033596114817991043911281370469562879131506842103264197773669481489154130691432829802211997081713806365437727453985127123556743068627859556276649360358420648756045433943852562227680019372895524199731320152874526400134995844739742060096585456226021779459307095520633317400747526593003279693881634815612344021880729263949215741343672191415118264522206862021791749992038548659366270070087149451003360896956729218677018565828587671700833993089992469974518705821322342317884279681309058488111253879774533019717641482914380167783763435784837499632824282663061115300085209078064108141452057599425164975947045234643469806925456609218202084327615087015923052153660256742318093340116229478057877008703143278177797740288938451460009428128913315006227063731401184874187802170289425412638939103157072308922623792140429278936710253359733045286407947155010614906986466731338304838968651374173388256524275907234641860530003440250163364491364389813695560003422824336997916201935437825) (instOfNatNat (nat_lit 362079193148359216186381986143570584374492067183773284968594195531649238665415566360121663849100098673705936348485818694100797528121491108134515072060915426724562846078739244648057842726827565050264698493233072708768525782498180328752022188645384158477410598520520609473256623732420710078844139906336366286206439873933459965211041935807909065096054440739363485135614835149792513322585841978701340466190383891072064645125356102071780151963545838817969516027802664230202488971808696901709305600064002821438448063635053088009975647810800093143149242818732207539826088432551411303245692847636901814809782764948954981597905524771835158138768477702369544548019312137164825139152812956363835855203334318791968257240563976852524144580079550903131923212925801304296483769207669229766353304494643632274885741438448384425865000417169544183077655703955475063007299269998794270591260235323526063430088379596985099781366956261186943759322062905410752250870442714361400332270711155162991638144655762652049407754144636209600777756666884408205808994955145459075197161137863383734434818126804301617791545593174634315071509026275965525114111784448031850239384282181830356873406013179996397091608150395334370745592413981932055406759492037296922593328024855444313632181948459058070854815771590037450830131608819214593711020862885245138685092502340236098613570071977020527712764681680422312768734350863729218906992844207987762232826646420367670943894826808427489134380406744163250562444461456233655811030340927711777475802441191663287722102404975444072724578163511947086771388242582096317429349812678746479203452642923111808156571644787636979316155614381781966157266569602786249314603850871302315353364247985250051366748125369567677628765154183367045102113860193158490653292140846966759193129515155785033596114817991043911281370469562879131506842103264197773669481489154130691432829802211997081713806365437727453985127123556743068627859556276649360358420648756045433943852562227680019372895524199731320152874526400134995844739742060096585456226021779459307095520633317400747526593003279693881634815612344021880729263949215741343672191415118264522206862021791749992038548659366270070087149451003360896956729218677018565828587671700833993089992469974518705821322342317884279681309058488111253879774533019717641482914380167783763435784837499632824282663061115300085209078064108141452057599425164975947045234643469806925456609218202084327615087015923052153660256742318093340116229478057877008703143278177797740288938451460009428128913315006227063731401184874187802170289425412638939103157072308922623792140429278936710253359733045286407947155010614906986466731338304838968651374173388256524275907234641860530003440250163364491364389813695560003422824336997916201935437825)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece260_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece260_q852_oai
