-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece253_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:42.358491+00:00
-- url     : https://prove2.me/submissions/d577dad6-e292-4930-ae13-3dfd7f5b72cf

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
private theorem piece253_q852_oai : Chunk 7572761300 7573377280 :=
  certify 0x4e757a144496388e1db29a059c1249fb7602c90043033f3d27c975904107a05e8be09eaf60272244a4b00fbded1cfd70cd65deaa5818e55b4382f3e6ecec083bdbc02af6505ddf306680ae214d5bc9171da8fc01e1dc053ebf57261e80e9bab1fb9781afb9410331d87fe5d403cf51f80ee6b09cdbfad6b086c4901de1712b0dc1da7680ca581242ee66115fe7f090c32c0c5151e3e46b021457e0010358c5d1fdb46ed914019e4e33e347ad529e80528301953a788b39011950c135b388eaf7a00d9d4a3b1d86e4a0f409109f2a42e0021201b7960328df259bf87324f03d240320b3d4d8da57767601277d6d05096e2a648b24060183d325c80cb26f8648105beb1f7b95c0373d00d55abb8bde1c17e7a0453355cfdb00fc10f40f14d166accb865a80be90ee401ac365fe654902c3813959b99ec0e156381252d7082e170024bd026d9878be72bf66c1d4920608629cc402d5351deb240989e3b2f3d851009e8004c55d815e8f745734501ec48c2d11e8166a047430cc481e4ab3af4085b1e3d71ba0cc99e81e26c30e4ed0f63321c500aeb89234e40878d6b2381b1c784e97d6fc68ec0307a632f63e05b12b2281f8daeab8c4f0eef5145015231cddb356f26a0091ff8d585ad7f0bb02998b3772b983287200499fbf45cdbe4ce40d6e5f4d4206e14dc81a2b0b8eda7628b2490c0c07ebe06f4ef64eb88601e081fafc4d4997df48348d6401fd89706a636c9dc7f77ab7ff57be68536b4501bf1a67ced414057248a01a49ebf1adc24c83cedf841db033fb81672f571a071fb537a324fe1ea173843033b83a9c801bd2b7200078bfa5de66aaaa5449353018ffd91794f6ffb9d7d1de7776a1c5c6b5006fbc7884ce49069445b1d2b80d4e2a1f2492e68dbecf2ebcb5ed04803a6a2807dba9a8f4dd13a146ec65759039fd886f030926a71f35ba7cf8fd94258f0c30270cc3a876a9556c88200fbf678eefc45d401ea00b16403d8fc1367e36b86dfce613696d948cf52bf0038355bb66ea295a632c1f2b202bc0196e3f7d6936f8cb0e5c5bcd70bafab376d4ed8054160bb67052c538f8273ad6519439412c3df2780e87e9e5c9e22cf88f6fac82674217d31c29f6b80fe2c82641923636ebe5802b9093307b62ffa28144b0ce3cadf8da25fc500a44b2f052280a89353a8feb8064b9f7cdd91d1db8f60010dffffe37a7712bb804494381a5813b7cfb931a047a3985490015fd966c48244d3d8200265e6dd7e297f2ebf0112c779ab31f7c60b82013837ed9b19a4a3390bcb0254665c673a78021df818d61abe89e379e2cde49022ead1ad53875d40fb3a580230dda8b202eab8ab0c0800bc800218000c80009800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7572761300) (instOfNatNat (nat_lit 7572761300))) (@OfNat.ofNat Nat (nat_lit 7573377280) (instOfNatNat (nat_lit 7573377280))) (@OfNat.ofNat Nat (nat_lit 36439148693342005552287292653075935343716764819068291577174328241970628495967591106594326923731252059182154062788256824331616072187422267295610065244026339216910114653278802180745668664932208022409366567288349147551199124747623703184042736681659643361442685702661912262515985521212881760674185307581219030466835927145538859978319168719489690982725400868661928965181025610781928589008892982021518984448038725582284910625911531075021847689145880141929921556801709348436049611647031405765521416317560430007677284697467338364715104717402707760570094292956544342953714026479102115872450141005879038457670375676479817914343828347213730911010991152045942002673739335928508145783390221545588461844727273881820874975600853073875661050045585800381932622659463116729216225372517294613799953316522640477916331450205804764847763684968914417974177202508381319915392605898413313569461735678054043083363440512978566407433798410068826571299910453898914989473167660405574491803750337399242506065102570669038541164709337898227627578851148576085688626961772811100335099714327542201082077045657143864094182735332656914797321472989042706203657557421777009214599285944459184268019082310149429822913893150597322777152319797448155862194221716216468611482096730778525967671814068089512869131755106423401157079003845439219405374339030306490933958942680655526014395908210641488538533770940195932473279458898654510651041674158753544769901819045936936645936346514926794359658804734305563832961779264064704954769638261379102677278677899166099907529798459746431928113529895376926731356111542400003802346532122333814347474640552921621224893154471143986650709817464600037014952829624415692360320427934511864302941120273768157400308492128578106368427160410082745824955728283475371914387920097844725139594376894674279358076674667477757657793835851392101642758678234465949826229976952027693075251188901925762409256956436637764802591466610161691957055211193028475313119209993635364144190118464147962376043354819899279289866972370926370203937050772936020685353519740436528542524981830894683903906341778464500450897542840327200758085188874377028961096241066028410002720216441417283902792672675204243561145622122016792321926802048094501497514725804164888842349090710187675105703004772416828870028908384563105864725361699749925165109987224625495052032986748969979741540443206240625299115850629356453889) (instOfNatNat (nat_lit 36439148693342005552287292653075935343716764819068291577174328241970628495967591106594326923731252059182154062788256824331616072187422267295610065244026339216910114653278802180745668664932208022409366567288349147551199124747623703184042736681659643361442685702661912262515985521212881760674185307581219030466835927145538859978319168719489690982725400868661928965181025610781928589008892982021518984448038725582284910625911531075021847689145880141929921556801709348436049611647031405765521416317560430007677284697467338364715104717402707760570094292956544342953714026479102115872450141005879038457670375676479817914343828347213730911010991152045942002673739335928508145783390221545588461844727273881820874975600853073875661050045585800381932622659463116729216225372517294613799953316522640477916331450205804764847763684968914417974177202508381319915392605898413313569461735678054043083363440512978566407433798410068826571299910453898914989473167660405574491803750337399242506065102570669038541164709337898227627578851148576085688626961772811100335099714327542201082077045657143864094182735332656914797321472989042706203657557421777009214599285944459184268019082310149429822913893150597322777152319797448155862194221716216468611482096730778525967671814068089512869131755106423401157079003845439219405374339030306490933958942680655526014395908210641488538533770940195932473279458898654510651041674158753544769901819045936936645936346514926794359658804734305563832961779264064704954769638261379102677278677899166099907529798459746431928113529895376926731356111542400003802346532122333814347474640552921621224893154471143986650709817464600037014952829624415692360320427934511864302941120273768157400308492128578106368427160410082745824955728283475371914387920097844725139594376894674279358076674667477757657793835851392101642758678234465949826229976952027693075251188901925762409256956436637764802591466610161691957055211193028475313119209993635364144190118464147962376043354819899279289866972370926370203937050772936020685353519740436528542524981830894683903906341778464500450897542840327200758085188874377028961096241066028410002720216441417283902792672675204243561145622122016792321926802048094501497514725804164888842349090710187675105703004772416828870028908384563105864725361699749925165109987224625495052032986748969979741540443206240625299115850629356453889)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece253_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece253_q852_oai
