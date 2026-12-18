-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece574_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:10.311739+00:00
-- url     : https://prove2.me/submissions/5807315a-f0f8-458f-a891-149c1290b17a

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
private theorem piece574_q852_oai : Chunk 27076141537 27095043940 :=
  certify 0xab959e56fdc45900a314030730159406885db138e0376071579d588deeaac702000de0007c7be8a329b694a9adf16580faa4d235af332c0b86c90198f3d138cbda458e8fe58077d7b028fc6e28e64cc901ba1a749f180c93c358e581864c44ab373fc250fc02b8c3ba67292453f558e0469e3bbccc07b378a9c700cc8777b9cf9a9bca46381a9bfc25520303a62031c025ac04b0f6278252b08e061802d22e066056eb0403c8040f67068a305bd8e029f9881efa62ea9313140e5bd0dd225e1aeb2de281000950003a7ced068b7fd7253e30c08004a8001b3400dfbdbe61e479e0f66807d9032ae92dfcac4b1c9031a65b105b3d8f84359e58068378d7bb32e3c7af2c9007aa735cddc3d1531063802530c6ee68eb9d66651c00a4ff70d5dcfe6e5078e00812826e6f4d636a8c3030b0d6c5a88f76ccbb8a000851c333ad6eb8dc430377b474864947b4abe180d09d9bf60f1593fbd0026afd17240bcefd8820222ae7f66ffb62acf0401f14682ca1c711022081adc06e3c111fa62bd020012a00061aa01e1cab85e0e5bb5658179e2490e6c16cb55fc500eb9ac8cdf051f6b72392031e85cacb21cf18aec300a0e4742d0bcfd695e181785dca5b9164fce44100bd60937ee28b01b7a0400254000b30302e25b8e92c9ed1c5058a0289c98d67bc09dee401dcc1e244f053c017da48100093000282f24e6c1511e88083af2c008236f724ef81611578e00824fda36e14f341e1c7029557bfefda11d2dce18096928798ca86e32250c0372fe5f349a67038d8607c19c4f8fe912edd991cb035b504d319ba568f7a075dfbb78280183d9da470085f45af423a79572004643accd495b45a86c094d640c7931d8427cca3d75fc00244000906c6cc7206977aa3014cb02258bbae37730af6b62381eaf78272f83866994c503cc8b39a9ba310930d8a043db1a92ad064a7fab4701482e2c3cea4de2d288a01df18e9afc4283bdd3140ea834cf5c709a6ba6080377ce80d359a3073d00b7192aa68833a0edf807bc8ae366a0a73030b1c00fd7068535d0edf7601544c16b49a8b3b7014181413994b479e476dbd2870a4b65c1a83f1846480588f5aefabd430b7f0fbb3d9012787d0d359aa369dc0023c00080c719df476342e1f34300f932bfac93b5f64f76381e70e11f3ebe78fd38c501966dbe0e8d46cd57a040022c000702a178223093ec7bbaf24005f63522aa7671dfb624810abae346ec1286cf70c08004380036800128000780006800048000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 27076141537) (instOfNatNat (nat_lit 27076141537))) (@OfNat.ofNat Nat (nat_lit 27095043940) (instOfNatNat (nat_lit 27095043940))) (@OfNat.ofNat Nat (nat_lit 78662276363782439223773235211980454986770775929230172607457829455926628037566137868143905683956532501742296694336063985408476061078954169593239599110053817971219867449813409238979920109353680692285970882582750348790674202851521461043027020776293067605837035518841265619214448456869713670710817864141077598114190551796495531538182008315682641170288298466591879894412299128315745792707169722090918834946295211067644373395951671972706174729774391520818429592727286926630917009399509658718095062161693143617874337737103609805524021711082263232613011865839156810653942871340816957614256638873471994488169903339365496408643493983722107046063450860614148713038508285484834123379961325250152302825029957095934527204876199390900088245328662169919933211423031139131225561080204825461179359666132792009074058438679975306203200189479147989366170750548095923951871647008127482246753676131227080054811093300833399849881421816520738429266581890268659583924356077959516839808751803405000642802053113680673554188492688727444630256934800232689893418533494844615948831774023788591819507017643852389654694245317932816579438818511086490586843953704099422594642560743818717883105317124464732169797830539535328838819436154862939460619598100659455076968990505624791553291279900642346259053192239766007244901975932741183205700266703614045877694074790531036590438740218113387793218682802841731529806880057138300470652083720365094909627523444311401311348127644802535029026107562978293412137183375559884225343071265992131063517163452076161176054241954596319851347430711446484306632277927081954759217529924905129683555642280112074063499394520487693019468933846558916925463666413120587678116080575507666670504144389950809131087685667431655187874846644949227812024253200973760896532734627612242613755512559333611512551005651830307735518189073718664156832742401336159490650893421675754466939837834665004256125115543836790951334910334165702912147037351739442218168184077963776669868536868402547683929988438044557036408965187172769054717894369523286423706566599108449338182681650487226981672468782832785863889122224205250946592779615867528157195483441289182305788899835907205886429979317579743467651959397708414320646) (instOfNatNat (nat_lit 78662276363782439223773235211980454986770775929230172607457829455926628037566137868143905683956532501742296694336063985408476061078954169593239599110053817971219867449813409238979920109353680692285970882582750348790674202851521461043027020776293067605837035518841265619214448456869713670710817864141077598114190551796495531538182008315682641170288298466591879894412299128315745792707169722090918834946295211067644373395951671972706174729774391520818429592727286926630917009399509658718095062161693143617874337737103609805524021711082263232613011865839156810653942871340816957614256638873471994488169903339365496408643493983722107046063450860614148713038508285484834123379961325250152302825029957095934527204876199390900088245328662169919933211423031139131225561080204825461179359666132792009074058438679975306203200189479147989366170750548095923951871647008127482246753676131227080054811093300833399849881421816520738429266581890268659583924356077959516839808751803405000642802053113680673554188492688727444630256934800232689893418533494844615948831774023788591819507017643852389654694245317932816579438818511086490586843953704099422594642560743818717883105317124464732169797830539535328838819436154862939460619598100659455076968990505624791553291279900642346259053192239766007244901975932741183205700266703614045877694074790531036590438740218113387793218682802841731529806880057138300470652083720365094909627523444311401311348127644802535029026107562978293412137183375559884225343071265992131063517163452076161176054241954596319851347430711446484306632277927081954759217529924905129683555642280112074063499394520487693019468933846558916925463666413120587678116080575507666670504144389950809131087685667431655187874846644949227812024253200973760896532734627612242613755512559333611512551005651830307735518189073718664156832742401336159490650893421675754466939837834665004256125115543836790951334910334165702912147037351739442218168184077963776669868536868402547683929988438044557036408965187172769054717894369523286423706566599108449338182681650487226981672468782832785863889122224205250946592779615867528157195483441289182305788899835907205886429979317579743467651959397708414320646)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece574_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece574_q852_oai
