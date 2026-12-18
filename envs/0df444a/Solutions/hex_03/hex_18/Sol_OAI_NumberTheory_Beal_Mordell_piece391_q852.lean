-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece391_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:50.616945+00:00
-- url     : https://prove2.me/submissions/14bb9dc9-6c84-4833-973b-b1c23b4c6994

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
private theorem piece391_q852_oai : Chunk 15182771508 15189973876 :=
  certify 0x12990aae593968178a78e057cf8469d25630cd8d3240cfa8c75cf1944522678e068300fc9ba4fa6a65691018a06546bea656ce9881a8d2408c8fc370be36503e2964811bb9d8039630aba1571c0abfe58a6527001112ad9607ef87df927527bbccec700b3321fa0a319405bbb9206873e76b3b1fe5c9d96cb02bc1e6919381f9923b6381ce8054058a1cd0a96f1c069f73efbaba90870f8603c4b6d2952866d788b3240c221c7349f2ea4d3a87960089c13abb00698afabf240eca6f8aa680e666fdf396061ecff10600700f86eacb00f3a111033861563e7e3801075f55d93af5ca1844901f47cb4dfca5ddc9e12e581b75cd36b47086f298f72c00678b41c6c3d07b638e9601b303bcf966a3e889c3021c5b59a44c69dfd8a1658060177b0da34726762a72c0efcda36364070cf04be4810007f00031001070004fc94995245e8f3bb15f52c08ba5086892e61c3fd3d9601f3ce78664b5250903c700e7fbd2f3978b50a438a01a79fa23979531f07040c006fddf91897d208e281d4539b7658697885f0c030a4ea9c25e2305a22281e61afd5e0779aa1d6b1c0d7156f86e71a8580dee481654423c74cb2c23e1cc90363db602176cd83d37ba580cae96fa51b03e3d0d14900cbb3b2db48524fea90658100111000690011b0007faa3efe1364c8011684f2c0ed21c61796747b032e281450995af7ae56fdf99c900436421fb2210877eb8a0672e95675502b282bac7027f8227d9f8e890ab8205a413d9d9276cc0cdc303c181ea8212d53ce3480af71c03e2ff801f961f19eca8e05e9a6a740949f67e300cb02f4612ee4eed8335be18193c357d74b76ec8398c903fb8f8fb736fa6b0dce381e482b7b8b39b110e6bc902035fc4041e3c2ee7c7e581001250009500131000a9327fc60ea72f4e14f632c0b1cb6bc3bb841f39b49e680769cac7d909192bbcd72c027d5d99f12b63481386077a835559422a0e3a49240c7fd277333bf20108cf960504f24342de243b3cf140a84c52d7c4f3818f0ae480e96838ecb774873cc10343f4790c19f0afc9e1818168927f29db0b12e4c903484e5e0e5bdc63f878a05b11b6055456538406c702baac93292322ae2b56381acd19fc250b2345d30c0a948952169d46f911860705039b59132108b7c30358ef0683ed7dc6dfa181e0c098f4834c90100b341628072c2d0ac0378b8779c5030f054ee938c32b83f6381dfc834b735af84ef2f1c08009e8006f7ffeb7ffe380002800008000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15182771508) (instOfNatNat (nat_lit 15182771508))) (@OfNat.ofNat Nat (nat_lit 15189973876) (instOfNatNat (nat_lit 15189973876))) (@OfNat.ofNat Nat (nat_lit 484652885471351774008605150714656429583186884829312864088676030309032675804048318044197449342420202807174543618096872820047803096136760549641177971683183867459351838499821923498833456719181194925932965853659582003484869200654371326000807028473853421287078695608129660762482684652355738582404615620994358539306735724609238892857485869051059546533252242411742622496800345977415663554402535643244908132212068788801455001925623233627209614330076283632530132300346463845841902287237882772584780249882430592470955116622619890996982849493164502863540903449516161617253407267628836380957593785326733491280487689727959597390028216892118314091238984257205987098849490681573053606809821791876923490646523685611420785735795991217339576266920118999581096883894124718163038900734950315084111416504378173347028637106207963684112868731608305748303230407869857935882505389422149480312194322519660671431612434098206781625046458176294962954654644516887437339768476270082459399347290727385905524582707701128358310903748512095620622263331929813426744879751710085077770655048391278838926497511783142770945422137706869286672743841540370218668480401266227805585379118271714184546774266315791336694054261114284401037294681122104949636116690108403392185630897714331402753155845030306224106909063140674385605075871040538609972862854890094097290981366997058537048210324524765745357459705140109462232243437591259472071754284922919942712592493255508869286982137079076892302247750805243952781648424375455237914075643089655287515532568199456631519910358311399873464805586167526708639584422149230510919255885349780914605674626036077622381889901019804997207453669827820559811965840789808418687344078252393097640005826145358430378696819844000366084852653731062560223756132022304318043972467967722519375550012662589952434780161285398914698791974256833607995857554682138963019076028536497915599009235638465508948246335631573864749621073087427452714809510405367753237395258067286289361950969755415925568252962380001361105898906618032208044417640010418426496284495961937150509191250545487212518487237499009237728601938273280610670186324496596941857708655302501218350104384913515179157380080674024175095513091) (instOfNatNat (nat_lit 484652885471351774008605150714656429583186884829312864088676030309032675804048318044197449342420202807174543618096872820047803096136760549641177971683183867459351838499821923498833456719181194925932965853659582003484869200654371326000807028473853421287078695608129660762482684652355738582404615620994358539306735724609238892857485869051059546533252242411742622496800345977415663554402535643244908132212068788801455001925623233627209614330076283632530132300346463845841902287237882772584780249882430592470955116622619890996982849493164502863540903449516161617253407267628836380957593785326733491280487689727959597390028216892118314091238984257205987098849490681573053606809821791876923490646523685611420785735795991217339576266920118999581096883894124718163038900734950315084111416504378173347028637106207963684112868731608305748303230407869857935882505389422149480312194322519660671431612434098206781625046458176294962954654644516887437339768476270082459399347290727385905524582707701128358310903748512095620622263331929813426744879751710085077770655048391278838926497511783142770945422137706869286672743841540370218668480401266227805585379118271714184546774266315791336694054261114284401037294681122104949636116690108403392185630897714331402753155845030306224106909063140674385605075871040538609972862854890094097290981366997058537048210324524765745357459705140109462232243437591259472071754284922919942712592493255508869286982137079076892302247750805243952781648424375455237914075643089655287515532568199456631519910358311399873464805586167526708639584422149230510919255885349780914605674626036077622381889901019804997207453669827820559811965840789808418687344078252393097640005826145358430378696819844000366084852653731062560223756132022304318043972467967722519375550012662589952434780161285398914698791974256833607995857554682138963019076028536497915599009235638465508948246335631573864749621073087427452714809510405367753237395258067286289361950969755415925568252962380001361105898906618032208044417640010418426496284495961937150509191250545487212518487237499009237728601938273280610670186324496596941857708655302501218350104384913515179157380080674024175095513091)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece391_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece391_q852_oai
