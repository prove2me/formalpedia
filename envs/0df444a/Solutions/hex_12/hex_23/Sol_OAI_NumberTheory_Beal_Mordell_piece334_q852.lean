-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece334_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:50.959522+00:00
-- url     : https://prove2.me/submissions/7b45a982-5b3a-483d-abc5-ebb09e0a14a6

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
private theorem piece334_q852_oai : Chunk 11456559656 11458395405 :=
  certify 0x12888d1dd9769c8237e068487ddafacff90c1040831f86dc97465818c13e680f8b04eb48de48c3dc102f6f0259d7b90b0f6dd9207a9fc3ef4fa7e933b035a39187d4816cc4f6359a04741d75f26debec4b040427cf278ddfab11e771da881f91d7118d20ec6dbce1aa754c0b7a59969064817a7d27f78ad929a3d037c4a3a6376365e8ddc92073f5cd1ef77ca6263040c90b9795d94639b86aeffd7b75af46f3b26ea508762e0dccb9749dedccc1c245dfbf866aa04c965c5d643636d3fd16b2616f73d83992c426d0d7440cd92283d5bc0c6854916ffcf54a69489a9e681b5485fdcac9acd4eb3724cae8ba5d391349a05bd133c60eac2136a710efd7b7e80c8f6231904977533aa45c9e22a6798c09639f440d89a41f33b324f6de636d7c639600ed0f9c63340b3281521441aeca7e081746aaf1a2c8026721832e6f294a45bb08c6fcb05e1521089faa101bc4a04216bd3031041624550666db77805296164097baa814502cdfa7e1cf0107edf5c1861b02df310151df044c5e4a457ed5602cc75ca8ca05c2cbdff6c803ceb83806a627edbfcc402d8a6e25500b586056dd17b1f38e050f9040cbf5099c99f39ba4ff5a3a4dc844a362945ed9034593eb553ba8f413644522844b7a60549b55f440aa1b2f600119fffdb613dee9864bd53379e380ffc5b5318c24332b3ff2c0d8dd041914cdaa6feb8e03cc38778b71ed5fbbaf2403f6b2debb9bced5012648169e771c7b2bb4385871c0d67e08d8aff86ff338601d8af8e30ab06f898b4702e630da24709901185992030849b5bfccb353b2147027bf4584ea75d8a77a052e57c0e78f0b8a637140bf54670cbf1073c0098e00b6da0286b097dd070404f9d1962b7a3d339d86017e95c6ba2873ab7037f0b924584e74b5df8190d180f6988fde92fc0bb5df56cc6723976e08048a5364267a9445efc0725942cde5306ddc8010bc2fa84b21cd2ec0c55c24981f75fbf64464815289077ba5a4b2dc0cde9d0a67d64aefe05b96030a7e0d9fd079762f40c470265794efbd6fa8b9604962b3ceb79aa3b703084b619867661302499206ae7d97c0e3bb8bc4847008fed2c065313902582026cb8b98da9e98833af56ad700dcec7f5255c2597c91bc96b90e5c0c8e06c9035b931e304875f69eee399f5b54b4efeff3f240bcd5a55f25ccc941e80b9e8ea27fee4291bbd7ba550030f8697c8ac577780eeaab18f4bc46bb0c01648152a41b65e028ee5db71dbd7b7ae487340c609f7f65ebc587156be93f4e21d9bf90c503caf6fb74a1f871dcbb351ab54f18b0eb14ada2cbbdae957f05ee6accfac5d7bc8e8818e2acac4da6ebb9b1b166575c3df3e7522481a2f78e25fbec7514a0dc9d5c3d240757ba5d04f1147b4ad1e88e84372aadbe3ccbd30144925588df11d9738f8d35091f3e7123c101c11b57be18476797a0653469686ed3e3d5cd59cf9099e6afaa98778543b374a39d0d012777cd7a51aa7440d7b80677014dcf7fb793fbd2f249ac0524062e23997b4f97e99e81b7ec114503554cbd78dcd839086a2ad826b3360b682d8b9d1d8c371e2488bf5fc65503b476d65c0e9c11b7717136df130f7bb57f71c0c1789d75acab541f7e0634d6dcf1d1d3fb961b5e4d7e0b3d6eb7ea717ce42023f5a72cdd642e9e06b64dbefcd7020fbd817202efbdb783187b24f686e0042fc0b3d67b7d719b7db868604552e59172a4f8bfcc3031272c83aed87112dedf9b4962d29498c438be1d3c06b53a65b2cbb5a7c7d63fd47ae0627755052aeaa56e3de0e1c97ec99d156e02ea2cc3cf30364b701018180c014a73db277f37274b8601e71e82c3cb1c62e4063370421fed00a604e280125d0e9492f915b900f6d335f93c9660dbb8a06564e2d3a8793e6efc302001f1fffd50115d78dd8781cf6ef920491e4ab3d7904903bd5cb023b7f69b95970e5fb006580376893e744ab92d7f0c0ecafe71934968da2386049073638cf1619e71314037c6c63f0c4fda547e0547217ab208200dd7040928a91c0d2f5a8e9a6281a9b364702e66e16ec0a5111216ceccf0544ad9607facfc117a209b302b88793efffc3890182381f9aea5c749cd5a2330c0534ddc5670f838b686156ea81cdd67ac657166edbd8007d8002c7fff87fff480002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11456559656) (instOfNatNat (nat_lit 11456559656))) (@OfNat.ofNat Nat (nat_lit 11458395405) (instOfNatNat (nat_lit 11458395405))) (@OfNat.ofNat Nat (nat_lit 90677963080118323930966374449385590309525588181347781823616755780092581573587410792650761700691805995631057855849217596843661455636772246945218114246849705436872787324898673474095857124760641371888484018463949941100056998063855941933409106313045484894077008669597262514869067705701574835196581317160309727840005917996097998857281232264679263628717172408167428885143212698710371981500692834873388733922280248557650533406915945341390001801413801890935827461821420333649931104157254491890646861771459291030054095924851122119207003512902558467925268571578838114037467904836982349121476171494765688567346177986863991669775411233893278523028010785826626016070879024733327106464554970787223661275152373497275878975402717608450057918174800778212424507727298817325349454602044768242754936683913207342821337498901859878179524808823520950628719964889373932435616412232947360990526246113791377748149981971823581703054106521587969463553935386653313215422356974261105551973582157373098605723853055253156514460951506504036468308157276480435305662855631162746915215401727699629897948949659038141055644995274357807634606220057510353212912735249632214575351995227245478619950654676398992958828158594693688325354837141681578668935658021871172429492147141019062858479630698663387319831617378952110036284589645661266218072153569042908064741828772458703625024136571662183331003161699939747507653248954972771578166657891627177914928883737780685515499913691780037922734402415984565258289160022549031981125476038271493170654954258792608188034047471175006566753047453671607857698624943402955175595795202907892257551103569507872503030064849453495909322631622676244238765701523045008196298354805646265175652883654073562695577345281661673994096980734948543734186476286802716760391860500499585792229550438143579884597512018461342694534036979598292313879396946518027076768543113526670146194405127161745468050731629262803380889814944939887882327357092707881443582780314538051839957075541497622508735996912846718062884351023671176295513330569497893508541518206706659813691246658011330622529780389987530918227765073659958516502858817997679946059956480375538623269037066841826157660904734006138780994839845661299160563146207003384391094530728321682519238037495007938728257099784746176415354563019164968873160572099420705298306124398056307442287817092460955806802846515294545600597916394670262373834185910512181806956003996391977497606143324801954574605380781359156189129613670227892376270454150269668726194338768265352769758384000012945336244511015709769921860600062513290649274959099812267921024855419604069952335488616570776153682319306105565359790803866968523953965619393842437035255468145551495528629177220047774506882058856584830732263033826429030384931515605700057944489294848661996033616373491022220150031049923919895454931752820239105860170677199747744203060315234216839059625996274849062683117690519686714517237503948614039833041012266692325024761886524149020664304930069078970134821055700795779840776245720827952439848473253634594455429034486376529189341007434161854333582088371863509391139630764361903119392337503245235234085550096090286151797303429325600071405441243024161347575661960336242748432644897747095256070985997913937753648345158112580931219749007482823989952766713959557941141994216760946982194303923731713187840385805823563885094250391182043547271858149711784088793139636578044541726862517640933006030116349789793923075986119782675210744250084314670259528350087439551563522090797207141028438831507396832900297425495452382935920241100116842789282795698947876818502077633387682823109170894729177740022182592964736822472750493225247405346341859014838900566051533590664911470191412052796372541970138524477953300815192716214274) (instOfNatNat (nat_lit 90677963080118323930966374449385590309525588181347781823616755780092581573587410792650761700691805995631057855849217596843661455636772246945218114246849705436872787324898673474095857124760641371888484018463949941100056998063855941933409106313045484894077008669597262514869067705701574835196581317160309727840005917996097998857281232264679263628717172408167428885143212698710371981500692834873388733922280248557650533406915945341390001801413801890935827461821420333649931104157254491890646861771459291030054095924851122119207003512902558467925268571578838114037467904836982349121476171494765688567346177986863991669775411233893278523028010785826626016070879024733327106464554970787223661275152373497275878975402717608450057918174800778212424507727298817325349454602044768242754936683913207342821337498901859878179524808823520950628719964889373932435616412232947360990526246113791377748149981971823581703054106521587969463553935386653313215422356974261105551973582157373098605723853055253156514460951506504036468308157276480435305662855631162746915215401727699629897948949659038141055644995274357807634606220057510353212912735249632214575351995227245478619950654676398992958828158594693688325354837141681578668935658021871172429492147141019062858479630698663387319831617378952110036284589645661266218072153569042908064741828772458703625024136571662183331003161699939747507653248954972771578166657891627177914928883737780685515499913691780037922734402415984565258289160022549031981125476038271493170654954258792608188034047471175006566753047453671607857698624943402955175595795202907892257551103569507872503030064849453495909322631622676244238765701523045008196298354805646265175652883654073562695577345281661673994096980734948543734186476286802716760391860500499585792229550438143579884597512018461342694534036979598292313879396946518027076768543113526670146194405127161745468050731629262803380889814944939887882327357092707881443582780314538051839957075541497622508735996912846718062884351023671176295513330569497893508541518206706659813691246658011330622529780389987530918227765073659958516502858817997679946059956480375538623269037066841826157660904734006138780994839845661299160563146207003384391094530728321682519238037495007938728257099784746176415354563019164968873160572099420705298306124398056307442287817092460955806802846515294545600597916394670262373834185910512181806956003996391977497606143324801954574605380781359156189129613670227892376270454150269668726194338768265352769758384000012945336244511015709769921860600062513290649274959099812267921024855419604069952335488616570776153682319306105565359790803866968523953965619393842437035255468145551495528629177220047774506882058856584830732263033826429030384931515605700057944489294848661996033616373491022220150031049923919895454931752820239105860170677199747744203060315234216839059625996274849062683117690519686714517237503948614039833041012266692325024761886524149020664304930069078970134821055700795779840776245720827952439848473253634594455429034486376529189341007434161854333582088371863509391139630764361903119392337503245235234085550096090286151797303429325600071405441243024161347575661960336242748432644897747095256070985997913937753648345158112580931219749007482823989952766713959557941141994216760946982194303923731713187840385805823563885094250391182043547271858149711784088793139636578044541726862517640933006030116349789793923075986119782675210744250084314670259528350087439551563522090797207141028438831507396832900297425495452382935920241100116842789282795698947876818502077633387682823109170894729177740022182592964736822472750493225247405346341859014838900566051533590664911470191412052796372541970138524477953300815192716214274)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece334_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece334_q852_oai
