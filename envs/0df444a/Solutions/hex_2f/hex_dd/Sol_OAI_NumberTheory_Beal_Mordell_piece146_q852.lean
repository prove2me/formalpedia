-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece146_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:38.942039+00:00
-- url     : https://prove2.me/submissions/e91293df-292b-4cc3-8ca4-d0ef8c890e3a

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
private theorem piece146_q852_oai : Chunk 3812597725 3812854288 :=
  certify 0x2a13ea969e903135e5450287fd86ceba07a649f80c082dcb607a8f70cc134d0245dc6bc10e38996f25d87d959fb649d6dbccd0195c6e507e5a0e30df80cf7d0689217d8e6b708a2256c027e30add82af8da7ecf6b75b756c8373e7b4cd007ce4fc22e1259a4d872b13b4e05366d558d440a80163b4f976068a3e8e05fd97e8deec4192b3f01b3de56e2062a4b9cad8a781171fb0e15525334e5a6b8941374502761569206478c37df912ac3c181e0c0f06078303c1815758211a5c76d00ee54bb55f82d6293e9e42658b71008675503c1731d7c2b24014fff41557b3c0a19d0b749c04c0bf29e481348be55c51b95d4ec0a9d14cc9b9bde723e65d482cb9c9ec5c2b25b2f5aa8c7a5b2663d387b8a41553f77e98185be317b6de69b4eaa1df5011976d97f0f78ca372855f58cfc6da13dd8276d1ca736f30d36312f7a681278e1ffe520ab1aba8ad20b4e7bca7322d9e017def2b5fc261cce8430285bf6d01f169520ed06fdabf837bf0c8a2fe5f9fc5c051b5873517a1e05d3f1bce13846d815e73fd174b85432bcfe9ee93b5dd988c1b5ea33a3b145ba7f7bc198a582d2a17c1d58bdbfced0c9046aa205dba0cf676db432db3338e3c50ba98b1ba180684e004a508f08cec0a15ca7cadfea96ec6a36aa718f90ad60993f439f6d09ffbe6dd8404eaf987eae065402bfbe726e9b3670a60f4fbf15ecd92049863863db65eec0f409f59ec35a2749416795272af09d8d99b3374ab81c94aaa6c95b244ad70c26b540776a81ff5ca7f9f514ccb9b5cadec36e9349d65aa480b8ef77fba854ab14fc0a7344391779d2ffe261942af3d911369897454cf19d8a9685adebd71d0f3f6428da881a36f72d3ccc4334eb7f436323623e34194a381011f87bb51f4934cfc0a3db1be3da7152d03fddba7ce39754cb2ca41a24cf46a9719cebad70f19df6ed75e9814c5fea74350b40dbb8986b95fcf223cb2498a6818008122578f4aaa341028773a8697af7c399015582b305c4441f3a2919180507aeb1accf5f46c7e2f910a225cab81b6930fdda7ae4cbc5b7d4af5271b95bf84866812885b623dbf15d27b0c0ac200dcd164fe2c19ab2ba6cc45893731b1204875f2aeb6c60f489ec8ddcede187f0b8ae02d8dad643034e7b6f248070b001603b9acf6ca78072f1ff0b3d8f40774102a8e706900b7d69662bed0abc81ef10c0689c2e185c0eaac5cb156e328f47ed8bb6aa8810d5e38790639e338f22370c518109f75bd69920615c1f709f982981bf025c6c9a0801a8894602c8bb6de814f7435652058791aad8ec62d6bdbefccbe7f032500dae01bbaec1f205398d3e1f41d1c2befb5c3241a96010fa458fce3036af50409a3136577ce93a2fe6a4ef4e395ebf733a837267caad87ded9dcf8e110ef5afa6aa035046ec61c3044ce3d69700da18da7ea26cf659e040df1edafdb30ba47c3029117dafb74f72e69827af2be4cac3577b58f8b5cff6be6c5b5fc22c8487a8ac2f0c5d3b601b9acd043b9436d3fe71f498bfb9512dfe8ea6818c184432aea3c62150c0a914fd5ffc7faac3e4261aac314c86f4750a5392aa92aad754359bc4ef6ce4920f8dab80c4c04b9a91ab5938f2001e1ffffdbb6586041d7ee0425f99a0441e96fe2345342a859fcf028cf461dc3d23e732bd920405ff6ab9bc384bfb867340803869178f0579f8a7b2680478bf6e5bc88018f371c0865be3dfeec44e54bbe4816ec6cfd98aaf745b0dc901ee962930fa07f37311a58125b387ec7593f05fd71c07890f5b818bdccfb9a8e00c22de9c711be745f714029f0857a7ecd1d70622814e74e49f72d6327d811c07b68c12338c24b77ca281402e5a2972844402fd1c0923ba7d27a3f08e3198e03224eb58bbebb8148f14080190800f47fff47fff1800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3812597725) (instOfNatNat (nat_lit 3812597725))) (@OfNat.ofNat Nat (nat_lit 3812854288) (instOfNatNat (nat_lit 3812854288))) (@OfNat.ofNat Nat (nat_lit 119048969555978474085823892213512753013832538913840172701001651714687653862670827463027869905372363038786132681500141505717799278571868004164719873936506257935505004968613194331694205842471914573507026146482872255355547045776223774692835523106430711434505401574482088073376970668634145707767949486071957442095004201945070894802131775015443881068352826449132621869663208977347403566032860965169576556792716972735026983115336273798526967768726945203920952675139823278965488717746051255276424550629123335087613348974177916099427970529862480682321013180458300809196258793229760365196314698608907206652880791023811434781135069164850804538889255462622669905162441293840531722424137183263896373230158429289012682585000597304604970758929979637221718461225698213896042385029721066377987665199456532648951655150551842283116448559112600876618723987504806599091307030112426373042811573488598480604709597386431963098344257805977493525815613200521084156023560434498827100167890391350690280125216242635993042910761181037920897364302559644275018066097900466139247033046777012270794809380467551512295867561308895154462848286665893265466584683421720415602655482028726841536571381162161572653065164163246902240405851219237490802954283607151865491484902046244059100723187106706172567895524915194144888830203530854157149146864309018359922852352288501879772871354217831928424970521101397933280662103264722855402204501229254146625467598739522366392425876122366858925426946070750077637592453858363712239054595573952693198993686580728035835826493629911010480117530707606765371111637415818940390498630135781854908369101922917618420502454488307810353098048963777882461850347530943133742612627915433051420079862043533080921225846217201214953210693463113829520576841690795378506124401584878728014758188014563544561028250919180375930729820014194029700278253783012191127642819732780702055771982302030650395590561217366508590207087801889752478779407292719899786237875159732768996138788202170840834573871001614952088742169084039012563636696676926739036004672288712036058730230616521135680995303154013442273457404371445335953848744259021364121988333462212747703388239676603855091319210254354550906133134995582678772749458013896195957397341947317756027299525876188328809768254348926933117077657696162744310816026175202463079223860394960521492772404165562709448655193895107396168633266462703461122160689681232906477913779099089941114014999827007723046030170204981775406071930780277306737372755929121472071207362413137544933724114320450371019161986521340386857843496533521568273179775486549565706118940294872248583352828578953558299240124290033017196959800492206933519439646344540134830257483671016616018047519880999873073864203856824342977629421790592203371062089273556024989199714044895786047412983238756086174255684804745677838817223362949198720234266886812634838841660256896891345032233660957340158724554920621718747796289341064797944096782036773168065788546915684110605841656111929692489386749663586600820275348527347064041421428738987696717345762575007389805876139310820293184510329714860062998830331076472578785568533359997923886469341879060426930235003475784765232257112193247416584443133857269134837561913151018180264291191641155813297997036450808677311185909148798263809537618555391074335081191591734277917690802208768) (instOfNatNat (nat_lit 119048969555978474085823892213512753013832538913840172701001651714687653862670827463027869905372363038786132681500141505717799278571868004164719873936506257935505004968613194331694205842471914573507026146482872255355547045776223774692835523106430711434505401574482088073376970668634145707767949486071957442095004201945070894802131775015443881068352826449132621869663208977347403566032860965169576556792716972735026983115336273798526967768726945203920952675139823278965488717746051255276424550629123335087613348974177916099427970529862480682321013180458300809196258793229760365196314698608907206652880791023811434781135069164850804538889255462622669905162441293840531722424137183263896373230158429289012682585000597304604970758929979637221718461225698213896042385029721066377987665199456532648951655150551842283116448559112600876618723987504806599091307030112426373042811573488598480604709597386431963098344257805977493525815613200521084156023560434498827100167890391350690280125216242635993042910761181037920897364302559644275018066097900466139247033046777012270794809380467551512295867561308895154462848286665893265466584683421720415602655482028726841536571381162161572653065164163246902240405851219237490802954283607151865491484902046244059100723187106706172567895524915194144888830203530854157149146864309018359922852352288501879772871354217831928424970521101397933280662103264722855402204501229254146625467598739522366392425876122366858925426946070750077637592453858363712239054595573952693198993686580728035835826493629911010480117530707606765371111637415818940390498630135781854908369101922917618420502454488307810353098048963777882461850347530943133742612627915433051420079862043533080921225846217201214953210693463113829520576841690795378506124401584878728014758188014563544561028250919180375930729820014194029700278253783012191127642819732780702055771982302030650395590561217366508590207087801889752478779407292719899786237875159732768996138788202170840834573871001614952088742169084039012563636696676926739036004672288712036058730230616521135680995303154013442273457404371445335953848744259021364121988333462212747703388239676603855091319210254354550906133134995582678772749458013896195957397341947317756027299525876188328809768254348926933117077657696162744310816026175202463079223860394960521492772404165562709448655193895107396168633266462703461122160689681232906477913779099089941114014999827007723046030170204981775406071930780277306737372755929121472071207362413137544933724114320450371019161986521340386857843496533521568273179775486549565706118940294872248583352828578953558299240124290033017196959800492206933519439646344540134830257483671016616018047519880999873073864203856824342977629421790592203371062089273556024989199714044895786047412983238756086174255684804745677838817223362949198720234266886812634838841660256896891345032233660957340158724554920621718747796289341064797944096782036773168065788546915684110605841656111929692489386749663586600820275348527347064041421428738987696717345762575007389805876139310820293184510329714860062998830331076472578785568533359997923886469341879060426930235003475784765232257112193247416584443133857269134837561913151018180264291191641155813297997036450808677311185909148798263809537618555391074335081191591734277917690802208768)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece146_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece146_q852_oai
