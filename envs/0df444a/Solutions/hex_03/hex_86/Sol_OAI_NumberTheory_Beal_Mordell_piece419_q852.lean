-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece419_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:44.600185+00:00
-- url     : https://prove2.me/submissions/620426eb-88ab-4da1-8b08-2b843f587d5f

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
private theorem piece419_q852_oai : Chunk 15376369864 15380072372 :=
  certify 0x600186000409ffd3771b6ee9178eba580a6dca9ca5c0aec7495c90148c61c84ab2240d7896580df34c020b4f967cda572c03c267112e1396cd1d8e480e8c2bea62243c2b66cdcd02d578a669790d4cf9dce5818a414e7c91d308821c32c0104db0ee7f13c8011a64802050eaabbed731f94ac902aae884aad0a9676b1d9204fa7736f7c4866d009c700ac26ac52570050adf8130fcdb2e3ab1516d314902aee34dcbde26aee2c8a01c8e5185d5b23aa6f35240360a7bec121dc44c28e48145e25ea5ff2ec99ae51c04bd4189098322f07962804be52a36ffb501596b1c05cbe44239312fae1fe2802df5665f9fa272ac5c50273db0a3b60faa11b7e38068b299c7b290134ed0c056788f9cf1ee6ca0b62813b9c95afda46ab7770c06d9033d13aa09288b8600c0a84e3d4d9341a5d1407e243d8726499c97586031f6a45132ca5e24843029063f8ddce16f0036181c6ee8f871e32a3d2fc01e1bdb4bcca5323248604cd1409131e204c83040e86e80695b24271d608199ab94f626b5956ec1001145c8e8610c0275f81c4de64baa31eebb0fc0c99bbe330ce20f9a7e0117f03b545e6eec0904039e2cdc4118897d2b47e680a5575486221b17cbd0246641b4ebcaba5ebb489a01fc7b18b45c8c1b77040c0277b79aa5b147c3e52680fe0f46eb85e08c82fc0f97ead90fca974671364818ea0f12cfa2d0a1bd015e36832f36e758a1f80c476ace0cd5b8ce779c9013796f14640e7ff05f818daced035d5e0b1f4103001e85cb9c1e9fc7a07efc053575594b9356724094f76a46915938f7607c60075711dd16b6f40f4b10226d0dee367606a35d23c2538baca1592402668a56b812e5691e818a3df49d587c420bd02faf8cc9e7b27097201297865a9a099a62a2c7036062a79ddf1d7d720282fa6f0912850b2f4090ce5dc1a9eaf3acbd8e016b113af35e0c7a0f40ddae5e959e9232f3018e0744e4a867149596bb02001ae0003e001ae0003519b8fb50fe650719fe3803f34672b7aca60b8bed2c0c5549d3581fe7bd47f6481960047d7b8a215a0204901eba1b48fb4d489672d920294d7a63d2c26a2134324059275f162436ae4ad3648195bc518ee1fe1c15511c00bd8cfd57844bd78fa281b317be5bedbf696390c0668d7424b95f7912186057d75b45a2350691f04029cc5d4219fedf757e01a6f8a7ccac112d7f040013022890a0a4e009b196075f98c677411dd70f408006b800288000d8000880003800018000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15376369864) (instOfNatNat (nat_lit 15376369864))) (@OfNat.ofNat Nat (nat_lit 15380072372) (instOfNatNat (nat_lit 15380072372))) (@OfNat.ofNat Nat (nat_lit 149123826241409190760552493738254629813505176276863369882631614331639725056305988707724158731259689593434279192300201347992476657764688061676020763332227635389170621843599543271390862788231058081623575330257353467976406007146261429956699364513982539445601179737067191368080139215385095809263483979668660846004111889939059393712531060828729878978299636935870946062958379411963175730204969002503664025998492595548521651620760470443601333772995958768362295994141558884868883847201865251986488640225501721620833934118109169296580251366379335272385400615164455288549360633153550556001929228853082321552412263391169708778220568260529745298073340451020632930296705577769288147512378709239737948501019711238381035933170331338074155395572301039290913068156377930176751472329438868614679483760899342233829165732355386354326183276887788681065775078101187399855176600667537181687714136266711902268928283557661364687390210484080500785832259585437300443186530373045092702225613833124544970622472422810571166582707834530207902026067169585945690395797554307263839802436799299521815554932438539469705673705621762591927386286365009249807343278710583206232160730068007089774316256219022836560177214690921736767096846078460506942817973216904183022113391420423500115574658115687834605197879211601164411620009791200031166404585888037887060729655121637733090625284744832856732621060134813831043635289850775801192767839128626554069605456577373526711328467889420156462607653201033705630459235983769599218350194034406707589888932053046575163361334574727640877502355738943172188475614700831035507398025932793089946797600800025106760299869822859531661541815407930884062302378636698080948425892209775657426000228635310722020152249090915366759521559776914560429996542514616049658953897038759756901893006389299922408794310561451466736145086913888660949190898252244410232387087442501644597626336798325624907000104149915395238603152849544640293535630199253963012540559553320720119935302323036316466841460472648649572788990670596885548455236264060903757435875672897813473495454918287838413966307802795767060147574719314029177757352433343156995803231216259285094999411265109020976577100015128281091) (instOfNatNat (nat_lit 149123826241409190760552493738254629813505176276863369882631614331639725056305988707724158731259689593434279192300201347992476657764688061676020763332227635389170621843599543271390862788231058081623575330257353467976406007146261429956699364513982539445601179737067191368080139215385095809263483979668660846004111889939059393712531060828729878978299636935870946062958379411963175730204969002503664025998492595548521651620760470443601333772995958768362295994141558884868883847201865251986488640225501721620833934118109169296580251366379335272385400615164455288549360633153550556001929228853082321552412263391169708778220568260529745298073340451020632930296705577769288147512378709239737948501019711238381035933170331338074155395572301039290913068156377930176751472329438868614679483760899342233829165732355386354326183276887788681065775078101187399855176600667537181687714136266711902268928283557661364687390210484080500785832259585437300443186530373045092702225613833124544970622472422810571166582707834530207902026067169585945690395797554307263839802436799299521815554932438539469705673705621762591927386286365009249807343278710583206232160730068007089774316256219022836560177214690921736767096846078460506942817973216904183022113391420423500115574658115687834605197879211601164411620009791200031166404585888037887060729655121637733090625284744832856732621060134813831043635289850775801192767839128626554069605456577373526711328467889420156462607653201033705630459235983769599218350194034406707589888932053046575163361334574727640877502355738943172188475614700831035507398025932793089946797600800025106760299869822859531661541815407930884062302378636698080948425892209775657426000228635310722020152249090915366759521559776914560429996542514616049658953897038759756901893006389299922408794310561451466736145086913888660949190898252244410232387087442501644597626336798325624907000104149915395238603152849544640293535630199253963012540559553320720119935302323036316466841460472648649572788990670596885548455236264060903757435875672897813473495454918287838413966307802795767060147574719314029177757352433343156995803231216259285094999411265109020976577100015128281091)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece419_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece419_q852_oai
