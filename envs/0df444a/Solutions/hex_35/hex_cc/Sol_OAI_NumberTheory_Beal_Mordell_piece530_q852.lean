-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece530_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:50.929189+00:00
-- url     : https://prove2.me/submissions/33c9f2aa-dd5a-4ded-9207-beb17fa0375d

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
private theorem piece530_q852_oai : Chunk 23170949436 23174553264 :=
  certify 0x1c17d4c18a7cd8325a0807a442aacb75a3cdc03d13897b94f3c57c448e019527944d72cb35cf17569ce6ffc84bf8601d3cc8b48f1a725f839893d700de47b77985422f479f9adc0b1ecf5c39de76a1340324aa8032b282192c22803ef5904775ab3641a1d71616c0c8eb976c05502c1c7c697ff6e4d1d408701b6a855002b04b52946156da159eb427838042fff92c0c4aae558919f94382080a0c0aa0a61d988cad5a78a0c030f266c173a558f616b6c88d0adb52ebd2403402f101f734b30a7e0086dc6e584cf13fe7bbcb005c3b9fdb7db259b76625649608525c1169354d01a0d6ee461d3976497c2db354b2e53154dc9030a3fd91490997317a0070a322843b0fb23d3f8cf03566d3a11a8956700027000150148cdda867974b8afccd00f5c6c3cd4512392eeb920550bb9901a3326e1edf2406357698b3d04d295698e06ecde103a96e28ecba4700b070dd0b034a265121806031d643ab551c3ad0c08f5dacc1ec4bd7167e03ce982aa75607bb8d0402dd102d2cac04ff820816adea42fdea4550e2b1c0b73586e8979de2057e03036f25b9e4a4223524700b29ba098f22770dd8023d5ed5ed2f81f312bb35d5c084b3ffa57cbed85c7c142a179913e36b8501d8b4c07ed8995d2e47b01c7c589059c8370ea3442b3cd001a1d34d7930fdeb1269e7808ce27cf1224a1cdbe0ec0e731af3b7ee357a4807d8034f72f32ed8fc100cf3780ba9dba63b04919eaa00a4e5e46bfdbcc3952533a03fb262264ac72680269f6bddd8e8d903e450303342ca409878a7200645789d33354e3a851cb0166703503b10561b4dcc5b9a8ed6f29a7b324032251d556777b67f7e00b3895dfb40b8fece77abb57003b27110dbf8d5973000930001127595d22780efb62c549038582cc8853bc889aed25808869ac2ef623cc8ab45039ca8a7bd9f6a8d5d809341e826f7db2a09251c055d62d2e5e17957ba84960278f35885bebc4be0f1405270de85cd96660022a4800f914e33673ab58cfc036bd831c1d24e7ca698e070ce9ab9c8a57e0a5a47026bfabee328f024508207e3cb030a665da4934302969b153f7995031d81dc4f66678cccde7e90c019386e57a195a755586010e20397c9fa8916104039fac1bf95294a05b8601ebaf9d79ccdd006f040ca621704892f06f4a0810badf9af13d6a303d03111c5ccbf33a9bdbed920237ca91df25bb9fd3f036c286e0bc7ce6200990eaaacda4f7ba7a9240269dbbaa6ebda51c8053f7261ddf563522f0c015cf6c3e663e5e56caa4806c804ae9d9ac014b7c6ebf26d9c51851c44d84428e03ba12eef9d8ea0b3b02fd8a757432c85b72018ff140cf7e2307d17c8e1b6403b74736af552fa5c7e453596c90ccdefe3fdc900db235866b0b8297201de3f1de29bae1f78c1dcf00cc15a808c73335b744272067630f2bbfe7e4900517e706a1bca4c47a00f44d13d9f06b9e53afcb00c3c775fceb676537a00339af9709c864a3aa29340507413b6931ed5a73688a5dd17a5194bad4500354ad4b9be73e5e7a0052c4030af779fb14396353005b812f317f5977021ef20cc9ad90baddc50078a42c7223fb707200d49b195e733cad95aad0d301857ec3a1251961c19bf21d82624f615c212400ca666d2920a4c0420801fc35395fa999e83384900a43325103de176a0ed566eca5c985c7d0c033ae4917c5be256ca08058d372558dd534f3ac54d007be9a9303365993187684ec878e4a83f00cc015ea5efd9ced74d8556b81e55191bd26f66cba36d95739c9a91e8c2b24807ef5c1bfa812c7a3d002ff019c2f2f26ed71d3d94b201610b6df279df28e3e376cb9dab5d70fe2b5e94a6024e1496edf078c352dd20dfd2b43a5783724810f5f73207ac9dc1aa631d34a022e28e01e883da4a71d3f55f0e662f64024a1731e9be4f5a7c5fc50ed2675f8d96d5b651002f2648c9431961a1cd4d27be656fa716df4b00abdfca47e7272a9e8202c5f6a3cfe9f53300a32dc47576035f58bba580b17da8f3fa7d4cb9396f4bc968d3768cd59bea6017342475522d8dbd04e9150970471a1805cd091d548ae8004780009800088000480005800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23170949436) (instOfNatNat (nat_lit 23170949436))) (@OfNat.ofNat Nat (nat_lit 23174553264) (instOfNatNat (nat_lit 23174553264))) (@OfNat.ofNat Nat (nat_lit 936413436446012603534402423197949324841606917074584720911274624448683593754763972791293067569674328997997467575756142948048304147158184018202364764481420619023164087657087325048017284910279734485658383160391022964631223597647679192688201829990921220609570635604463665148672805391426343840967269485641520053484623901885993849599547125323181555883396129759155292171014796669121933127292791060198105674588366340516930523997507719210714981489393200552431060354984224553487799439886410213321124748962526473798377711165923293752976423589255004631563088063222592224104563395485438881891680257143453562748780584322240899788207356587725311257302436500888840014846716826080847661028672590569769997834993787879351393861094007636732273381422957091427686720211990647346948808656053355112985569651432925713946084036094195576037699132255171326497534088353766144967710012717516739798066882049561197943086837444239000537821768377231739837423182842140164579215068811155869632767762060490108734850348818980927255758221954273839504711427631362866611898325213064744322861517903842824812945778660143670794410691818489956039768011604478523334708370789777680357897770130656793267683464894432209596441521192009481676057933267975730059136954730309154061717930822194093175047798792035061444986000978594512423087674413484807188599491746399787671361607761070028383309431363833793141568995883235387025206647525773998190467393987048913964739253825393420222208657058177292330360524745649091843481692756390467845686849127967477757320273372655213367100934185656576893612267103413351683972518054972884136489080270215498804294612642822444331730608292488730734003951068452812867842078910882685423348748424772719011640571310273864951056860360337768129567525855015825426526008129705172317585080236788823406705739637857766211296616934209952999062386741049615866812958772713555879990434652660008200767828803135459271341054858673721136720380383184183065627936202077330278213734228165374141589894286712195274774020133623353793314898447755091467556424726822739748236479219483512095477680541148473717203738978956573994430300420373716137935584346549908958720488363792937406556336582650755020986747153860257436009804404451105392009621495197107681614602098127327566037074100186628660189712112370437901306939574095402243679312088127009158747471982671041009347065963893758725606278624488905607490058152778306788981000759320984660347851073862581055480008603267224686378363395818965118469930803818659852198080158614147595398235711767467088829599929377170389399452486051663279365776867143757994042370327827110127196206270168005902886257727123015040130866692052566854165694574900382272845923282804566086454149697106061108052115059823791866422842052529939398055100849923718628386539121266144818021919527849648524699320814841371762891292799127576762650254473391216752130407906556010996635757459797641286293900913777140259137145864160240698509159901152481622835763986600133552865822704215858164146335133424961462770848897627462811266973122873261096492126896277812799147921594800037812568505505665029179587140134414037890336283672335731031252960232185982966266619490920617045865630025096746929970788275624798026406296107567603248327060907374665963220463507909704183365543261454381874868060312608032218063181841494376580341940455018697347542665458156524744590137410018233024811428165424614311645975941928730241621575748825562841945893727066950746915813186449082238114891968693446875427822522833185259067389431677671034187331403578143569188341026531181243545608456089935187956527604452649058811820040770295337686771184686070506860594224437201004372898983125188613) (instOfNatNat (nat_lit 936413436446012603534402423197949324841606917074584720911274624448683593754763972791293067569674328997997467575756142948048304147158184018202364764481420619023164087657087325048017284910279734485658383160391022964631223597647679192688201829990921220609570635604463665148672805391426343840967269485641520053484623901885993849599547125323181555883396129759155292171014796669121933127292791060198105674588366340516930523997507719210714981489393200552431060354984224553487799439886410213321124748962526473798377711165923293752976423589255004631563088063222592224104563395485438881891680257143453562748780584322240899788207356587725311257302436500888840014846716826080847661028672590569769997834993787879351393861094007636732273381422957091427686720211990647346948808656053355112985569651432925713946084036094195576037699132255171326497534088353766144967710012717516739798066882049561197943086837444239000537821768377231739837423182842140164579215068811155869632767762060490108734850348818980927255758221954273839504711427631362866611898325213064744322861517903842824812945778660143670794410691818489956039768011604478523334708370789777680357897770130656793267683464894432209596441521192009481676057933267975730059136954730309154061717930822194093175047798792035061444986000978594512423087674413484807188599491746399787671361607761070028383309431363833793141568995883235387025206647525773998190467393987048913964739253825393420222208657058177292330360524745649091843481692756390467845686849127967477757320273372655213367100934185656576893612267103413351683972518054972884136489080270215498804294612642822444331730608292488730734003951068452812867842078910882685423348748424772719011640571310273864951056860360337768129567525855015825426526008129705172317585080236788823406705739637857766211296616934209952999062386741049615866812958772713555879990434652660008200767828803135459271341054858673721136720380383184183065627936202077330278213734228165374141589894286712195274774020133623353793314898447755091467556424726822739748236479219483512095477680541148473717203738978956573994430300420373716137935584346549908958720488363792937406556336582650755020986747153860257436009804404451105392009621495197107681614602098127327566037074100186628660189712112370437901306939574095402243679312088127009158747471982671041009347065963893758725606278624488905607490058152778306788981000759320984660347851073862581055480008603267224686378363395818965118469930803818659852198080158614147595398235711767467088829599929377170389399452486051663279365776867143757994042370327827110127196206270168005902886257727123015040130866692052566854165694574900382272845923282804566086454149697106061108052115059823791866422842052529939398055100849923718628386539121266144818021919527849648524699320814841371762891292799127576762650254473391216752130407906556010996635757459797641286293900913777140259137145864160240698509159901152481622835763986600133552865822704215858164146335133424961462770848897627462811266973122873261096492126896277812799147921594800037812568505505665029179587140134414037890336283672335731031252960232185982966266619490920617045865630025096746929970788275624798026406296107567603248327060907374665963220463507909704183365543261454381874868060312608032218063181841494376580341940455018697347542665458156524744590137410018233024811428165424614311645975941928730241621575748825562841945893727066950746915813186449082238114891968693446875427822522833185259067389431677671034187331403578143569188341026531181243545608456089935187956527604452649058811820040770295337686771184686070506860594224437201004372898983125188613)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece530_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece530_q852_oai
