-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece723_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:29.411411+00:00
-- url     : https://prove2.me/submissions/94bd3c85-2c19-4684-afe9-98db1d8ddfe7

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
private theorem piece723_q852_oai : Chunk 45369266568 45412449288 :=
  certify 0xef2ab049e3e5dfb0d1c7033f17bbc9c54e63286e381a24740fad9432a65071c08000b800068001d80005159a53189cbaaac9d1d96035115d7557ce5e749024b016911df40b4372e2b9192011b7d22c2a4f1a3e6e44b0039145126e5d4f49d599207c99ab2601fdc093a0c7021a37ca4acd8173db88a07297005b2d7055a6e147017f2c17945bb387b7a0057a9d9a98d92ceae24700693410064029f20e9a380664559fb86c5eebba31c074a76551ed210955186067d6fefcc896561244c703b5b51bc7895bb353a1800830667be6af07009c5020007e00016000820001002a9980eb611769d60a580d609b27d7edc7ff8aac9024778297ddf942cc1db9206a1a350be35c1cb51430239f0f667b343a527f992011413271f5f37bbf4f140261bc684e0ed1c3942e480447fa5922c4ecb46031c0910e0a66d149211776280bf8aeecfdfc8dffb70c015a03df0c00ddf903e281048a4bf6bbd07333d030de66b857e85a97f61802b67017d930dad6ad0c006f31171ea70c91f2081bbbebc12562bf754fc0800218000480022800031eaceab244296645d659602b48e05f13c2722c9df2407e627dc06c2264d513e4806e574a3fa58131d910c00f394f048531d2f7878e01cb768a8672c9e4c771404dcf2f3e2b832de8d86075a69607a32a180f3040330297e1cd459a49686077eaa773c41d3c14f40e62580920484890b6081e15729b33b97a21bd01cca828b4b84611d5269200e5c6d99971cdd18f4080022800038002380002cb45d9f43156470a59f960012f4ee72a7acee3bdecb0067e7a2983567f3a71d920151b5595081f66d5b94703c577048510955e84fe3806385578300de91b900ce370e8f2371e06f8201aafbcc613161c76f40c74683e16dd3885de8072b702d8a7abf206fc02cc94193893d7835c27960781c23d48604addbb00c689fb6c28cadd852b92062965e6cdc2ff86bb0046efab44ca0e0efa7f9200e36e9cf02c5fbf8f40832d05dc6e6d6b7a2860113dfcf480ccc120e7140800228000280022800011640418c622fb8cc98606e1cac5b43dfd6eac53240cb87a47098018b7c7599600ea0d1213dd2816724d24018ff492caa1db8203628035166d582c3e6ab6251c01f9b3995e210caa5818e026f924453e5ac3901914015b518fe3c480ce4d860181b13bc959e5781bb140cbe8bb7b937ef3aa7e013be5d7b0b2d353af04037e1b9bf09a03cbd14f9606b5387b0f11e802bb00f06605cc1071b22212258196ee6d6064510446fc08c3ba06b27b8f16e01c726a36681cf8245f140083ea0225f2175dc801b5bbaf5ba54d8f14100726147ffacd34f45cb71beb80275413238e422edbc80022800018002180000c19860beb6423b37527668052f7884e892941b68472c0800218001c8000e8000080003800018000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 45369266568) (instOfNatNat (nat_lit 45369266568))) (@OfNat.ofNat Nat (nat_lit 45412449288) (instOfNatNat (nat_lit 45412449288))) (@OfNat.ofNat Nat (nat_lit 237260509800909119733371008154506612888783255510057064988532997588926553871016168949344116916534510247950642286499944502927554840868443835407073869691552572566285276840912511538184901324264652961443804226518131904611831206956928251365091611891186696981307263774853915251382336283827627422081716435607555928060810927879940585934742372408369826678797039957243840113583226856908064653907091864769697728048595172661562611823429601243253266336106559734041051740366877768309533196826713232598433621051763423777751013702322468539179812679537307465438458255161032593882307974884664942005722985786790426748933568395004786764565668578988848672332127986218812004071433014001370156962064386740390910560677138845551348754620640172195063788553995742575907129415817256708073975690860143774378797332839456159051391873556063000774657272974793803874563084684052267728023178764452544021407128155166688283321245986890922702221189065012358091520983290963487372302036608257307923040713709142965208443524274472290265931229800667524453812559182909872949658695340718169971008999439615554765767261075709500090751618568083214356579114996202710047577430625460574077908934800100303895899240142731385943058581998266864629878872718230530151314256292987327109765476182499593753938736876886504185769139755729529022850136563306451640047075660269102603392388478617573071310061859986089844245955083307543333897394287729511231397937309003420403200604487740343323801690729932823295462456577197512437920958441460699062092572087033808736458173577900586886013707852843260844544219400822921672271835639645353999801193892565008395466770227724159068094567409555504504437356593400794600808442870029284807771824471948062033015974596055015859503426493722926000003027581153141155013979507541246352507712644377775410492066054072005957212298615381862305554016515101603370792076538315588229453248043941894084062734246064152235433626669624344920007575581988046456672030034747801934001257261095403222526693908886941841556719680897755961501849085349582479699441462019704041501890450586500657514004399024136878428367047054493982273798826704915250872375022405979553620691414716871521470456860559001709141815596431051616174231521210751954560152473001152347928005115663712954914495465563694457919214495833897888014403183614624826548999799136284794886306679751620819260260121822854802761404498851579537809719215485874017249078553840898585158934092996225219931711889892707077705060827937946141132343871168208417849355) (instOfNatNat (nat_lit 237260509800909119733371008154506612888783255510057064988532997588926553871016168949344116916534510247950642286499944502927554840868443835407073869691552572566285276840912511538184901324264652961443804226518131904611831206956928251365091611891186696981307263774853915251382336283827627422081716435607555928060810927879940585934742372408369826678797039957243840113583226856908064653907091864769697728048595172661562611823429601243253266336106559734041051740366877768309533196826713232598433621051763423777751013702322468539179812679537307465438458255161032593882307974884664942005722985786790426748933568395004786764565668578988848672332127986218812004071433014001370156962064386740390910560677138845551348754620640172195063788553995742575907129415817256708073975690860143774378797332839456159051391873556063000774657272974793803874563084684052267728023178764452544021407128155166688283321245986890922702221189065012358091520983290963487372302036608257307923040713709142965208443524274472290265931229800667524453812559182909872949658695340718169971008999439615554765767261075709500090751618568083214356579114996202710047577430625460574077908934800100303895899240142731385943058581998266864629878872718230530151314256292987327109765476182499593753938736876886504185769139755729529022850136563306451640047075660269102603392388478617573071310061859986089844245955083307543333897394287729511231397937309003420403200604487740343323801690729932823295462456577197512437920958441460699062092572087033808736458173577900586886013707852843260844544219400822921672271835639645353999801193892565008395466770227724159068094567409555504504437356593400794600808442870029284807771824471948062033015974596055015859503426493722926000003027581153141155013979507541246352507712644377775410492066054072005957212298615381862305554016515101603370792076538315588229453248043941894084062734246064152235433626669624344920007575581988046456672030034747801934001257261095403222526693908886941841556719680897755961501849085349582479699441462019704041501890450586500657514004399024136878428367047054493982273798826704915250872375022405979553620691414716871521470456860559001709141815596431051616174231521210751954560152473001152347928005115663712954914495465563694457919214495833897888014403183614624826548999799136284794886306679751620819260260121822854802761404498851579537809719215485874017249078553840898585158934092996225219931711889892707077705060827937946141132343871168208417849355)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece723_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece723_q852_oai
