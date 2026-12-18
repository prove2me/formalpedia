-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece510_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:06.120929+00:00
-- url     : https://prove2.me/submissions/0657dbbc-daba-44c8-95d5-c5278f6d7ab1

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
private theorem piece510_q852_oai : Chunk 22867429712 22872750632 :=
  certify 0x4f5aa1a0a11884c88e1802827170c4d8a378fbbe6ec16c00add382e389ca0a75f16f3b3dd401afbc83a96cf00a6a469259551840004c0001c5f2c15f59979bc0aa3f340195baab2705ca797038e01ee7747d0ba9c7559f54b0394724ba9a0e426c6519201fe9bf744ecd892eaf52400e40907d9a95b0a8c8a480736e5abbe24782afc1000035a855e52dda8d8e3804e886b69f3f8a03ccac901508cc0978096f353e18192d67df0d68c98642c5028a5b6f418e15f33b618034bb9dc850301e9e54500d614793d52f75d35f8078a44ffd68a7a558131c0d68c59f707ed451dd86020c3dcf8b1cc3744b430098738a02ddd1f97582047e9334cdde80cf1bf006dae6f631a5853e2e1812cd403e64f606cfbd032a778d1eab2cc5db82040e74085093890f935fcb004363a37256419577a01ba9baf84db986a8ecc703a6cf719301b93a5d8008ca3b1e6932072f6fc9030e2251040b9dcae9f818150e479f212301bc31c04c03111ca066a1c638603099c1177347beb7019bc771cad85cfe9918a006047a646c8d682d93d9aed7022783e057c08e4971f17cbd40feb2bb8b4bc300b215e023866f3a0b0999bbb200ff0d73b70730b2fbf408b494bbae7628ed658188c74ef015ddf103c1001729b6d6975c4512fda9a20008bb66a9fdea6d3c3dad124f46e2436cc779606b42e952d5550519b0400329b262d6b5ac2a24604ea81da60c1c130370b4ec06a527ffea9e9334fe6580d5fca2a1a23b5ff44100c8c9d7c823d43a5bbd9200cbe2b8fb00ec7bcbf00bb951655821604ac18a014b59b54462d3b5c6b3e9d3039c654440438d770792ee9505596c3e3cdacd0087976c7e67258b7201caf067343f4f2c8ce013f540c367161e7d555b222d0276bc891ade85c70027cb2a66bbb166f4820056924ff0a91f268bd8c1776403112c8532a9be65e9fd10fff554471d057e13402d05b8223eef5d90e2ba842b2cec14bab1409ef78aae8e9c35576028300f1313b595389596ea0c013bcb724cd260206c4ccf1260669b56c90028f033610cb20d32a9835aa00ef34f981c8073b6ecffd176c34a9b38516cb01aa0152c81cfb72d6c35f928b9bd7f6794d3928e00e94211b502607aaf403c53298e0130cd83ccf1111b6022a297de82eb7d36f49873726ded443df7b92f2981c262dc867c2ace83786d9db56a35fe5a180296c1d4b6692cbc833fd70e90883e95820068ed0cb3c9278004380002e83c5b12a347ff65bad9601b815d3dd6d9c0b9bdacb023e0a708e94233ac4d19203b2c8f03db4fa0c6e632406e11e6a0fe4c1e42b6280fe25b326b6aa05bde31c038e7087736dab934578e038372af0b266a9e9b0409c53908b2fc887c2186009101215fbde2f2c30406ccb8c4ad4321afb7e02e9b62479d76de66f40a26642f4b0383a0f7e05e098f501cba9814991401154f0129c85f66e06607c1a3d0099b6b75dcb0343287851e042e7fe549200d32479b98e5ad594c300a3acf15a167bb1b806da46c68b8f79cb824873c0c1b8d6ca83964557f8600f800f639e92b3eef8bf6d30064c3bb47206ad1b7a3ae1cceedd9a202fc9c900ec9bb258522398e7a00f89a14650c7648913fbcf036540960cfd83d69c0f54d9fddae15aec8a470060d602044390dd7019e82980dadf756bc0bfacb73f21bf1322b17c17ebe268041230b42804d19c3b0c01fb92bb253bef15f58d5e881a5b3063ae2b8b0d70c50f41337e53db8186287a099bf29edc026fa6406925acc362999ea6010512b7b86b9e32e4eb353f153522a25d81247f9f700fa8c11544d573321ff57f739201dbbeb79d0a449d1b770b9c3740c4af94716f9050dc7c4f1f69672f5f43062c51d10117bf5777a81976b00085000037e9055da1b190b2aa1c9016af4e8d21dac44df256580e52c85661e3407ad1eb2c0a6d75c266e49c032549960794365d6adc77a9bb00f4b7b709c2f385b481e5804757d896b2644f39891c0c106409ce1ea9a6e46648113bdfa3e7938adace84901718a8ab33fdd557202b82a7604e1c514e87140800418002f800058000080003800018000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22867429712) (instOfNatNat (nat_lit 22867429712))) (@OfNat.ofNat Nat (nat_lit 22872750632) (instOfNatNat (nat_lit 22872750632))) (@OfNat.ofNat Nat (nat_lit 7413063939401644829087181741156798083551705822225099514319590184020047879006028150599980005598017823907537010702399216537027805771068465777078558661768032650320912409547589473334946854059130220417332834051121512329500602631378657186976072743714708000533701824842271512206376312088810169084174775192579850974811178228676278364568250642958069402496387287000730853318431987997974125803735686514619322418209679949617865133119783532373477066733714205802343374659919015020741590852830424161613909619739875510726219192985357327221929136984493777118829057309158156805609316768498941811861358294446847857383163574705438527374014980097788409529232621164227628550861045335051272984346632033287545020744913352701921641596510229381745150639294312715531841326446076203723437850286007593443644852097996734519536572607695958464150240848882829228940274674253670851771496481376965573309113464727980233662140439469459448823693233561986841218917999335529301771505419312162328360101637180382348766355683966705549953188191576487123595314393423482050605849335407286104350462584208745720169690264860823948223351215695441398326932060245211667713829914879997135984209510021591623334662783603646948669056773492876246820042252219954940285767246489568301955283720990201874704776700366904250990753239852850429413257556548100391893242644808768131501424927162010056666672252517238991067137152047013002630600512995266606439294017144120990255828196183064811951152844444077865604221422456910103857118945621304114109452344508370569927371357398562475300698020196330946354617778142116891724641138719006583415206180477262549543315810248643549553591154086735775569459082417742520437788365231008063599282047693675258246683546044856384786082195582327529792210053497551170508276313701143963319236880920939458895909083363005837799298260822628151201665728871114157370370968450044119345731359426801020315962795241783191133596924172568560450351313929052210519669211174508773725568024718542212489146720239794512716828428209424489719439283884615695998088510029180815791147340267521295442954151873960794124412926800298327609135477078787501793102032857009370861159826388496788614914062230510781709211198593338918816350012683678904420988115309101222733029025413510646343680619335455645499078827201681883191432793628864401509822453550292907099568387654834141274589257100084130947684360521071675041594826631104793472040397052010958888426245618698979025564092533879861590134449620150184385301223148902071371693060378277711613393926975283136544398605477797014669581437286712685236718896258195274612875362405605236354716916313215810842653909334552130667064691248875878479059528051383401028997504137306327637715301602972021446277787223669159574529371342807526376645741330825782078675986366571638770061926618256293722072884892282166362379117374547034874411073634341136558768767876097583813752408961671562720277274399859836214209805898148870705493322697275859336128461217740712725007862564013614429193529733336838627662071873248686901938734104456797357136069277006094951854353100866697095095412667355084751333456136383960061924287856335264889773000617596776320181887144817836365617664223567416777478067858807975127446834468683459419117165755964066241064033563349997217241416236454566396276197941349961698126379309886302733466121508429531323837310043198080678140882720489844660104520151726292203484509931745427403547376902947350305255558805815091333091444498666742132981219382310167616372807895392323687486516456999867713738319428519714491018222997331857865416292181089987428677965861707782206906068975057672934098731013) (instOfNatNat (nat_lit 7413063939401644829087181741156798083551705822225099514319590184020047879006028150599980005598017823907537010702399216537027805771068465777078558661768032650320912409547589473334946854059130220417332834051121512329500602631378657186976072743714708000533701824842271512206376312088810169084174775192579850974811178228676278364568250642958069402496387287000730853318431987997974125803735686514619322418209679949617865133119783532373477066733714205802343374659919015020741590852830424161613909619739875510726219192985357327221929136984493777118829057309158156805609316768498941811861358294446847857383163574705438527374014980097788409529232621164227628550861045335051272984346632033287545020744913352701921641596510229381745150639294312715531841326446076203723437850286007593443644852097996734519536572607695958464150240848882829228940274674253670851771496481376965573309113464727980233662140439469459448823693233561986841218917999335529301771505419312162328360101637180382348766355683966705549953188191576487123595314393423482050605849335407286104350462584208745720169690264860823948223351215695441398326932060245211667713829914879997135984209510021591623334662783603646948669056773492876246820042252219954940285767246489568301955283720990201874704776700366904250990753239852850429413257556548100391893242644808768131501424927162010056666672252517238991067137152047013002630600512995266606439294017144120990255828196183064811951152844444077865604221422456910103857118945621304114109452344508370569927371357398562475300698020196330946354617778142116891724641138719006583415206180477262549543315810248643549553591154086735775569459082417742520437788365231008063599282047693675258246683546044856384786082195582327529792210053497551170508276313701143963319236880920939458895909083363005837799298260822628151201665728871114157370370968450044119345731359426801020315962795241783191133596924172568560450351313929052210519669211174508773725568024718542212489146720239794512716828428209424489719439283884615695998088510029180815791147340267521295442954151873960794124412926800298327609135477078787501793102032857009370861159826388496788614914062230510781709211198593338918816350012683678904420988115309101222733029025413510646343680619335455645499078827201681883191432793628864401509822453550292907099568387654834141274589257100084130947684360521071675041594826631104793472040397052010958888426245618698979025564092533879861590134449620150184385301223148902071371693060378277711613393926975283136544398605477797014669581437286712685236718896258195274612875362405605236354716916313215810842653909334552130667064691248875878479059528051383401028997504137306327637715301602972021446277787223669159574529371342807526376645741330825782078675986366571638770061926618256293722072884892282166362379117374547034874411073634341136558768767876097583813752408961671562720277274399859836214209805898148870705493322697275859336128461217740712725007862564013614429193529733336838627662071873248686901938734104456797357136069277006094951854353100866697095095412667355084751333456136383960061924287856335264889773000617596776320181887144817836365617664223567416777478067858807975127446834468683459419117165755964066241064033563349997217241416236454566396276197941349961698126379309886302733466121508429531323837310043198080678140882720489844660104520151726292203484509931745427403547376902947350305255558805815091333091444498666742132981219382310167616372807895392323687486516456999867713738319428519714491018222997331857865416292181089987428677965861707782206906068975057672934098731013)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece510_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece510_q852_oai
