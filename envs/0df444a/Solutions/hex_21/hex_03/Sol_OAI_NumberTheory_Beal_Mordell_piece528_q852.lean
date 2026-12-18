-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece528_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:48.77896+00:00
-- url     : https://prove2.me/submissions/d0ac19a3-e495-402f-bc72-5234ad541700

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
private theorem piece528_q852_oai : Chunk 23161953896 23165667924 :=
  certify 0x4b768759bfdaaa967a0336e025dc109194f981cb01ddac46285769b1fb0792026fe660fd1b6cc05bf001a304b7fe2613c22f8a068d82c49553b397d5114046ca2279b680e8ccd86016e5e98ae01ff1763b14028b79c13011c775c8180dbadc2755cf2c27474d036603877da5a8d2ba58a05d6545f4af5fec4069d7181dd455d195e80bdb74fdee1b63cfbd00797f90077aa783af21815342e3bb259382dc03f653645e1994d508a2801a9dd363e57e26485b7c34c0656e54c60a677ae75f9a02fcbcd0f2c9c95c3004b60562227d505319717a200d457aa62a031d8e3dc148b84d5e065ae5f18e06320f90fb3e9f8493f0069dd26cd90753e217e3804dab7fe6c1ba556ec02f47c9981ea4cb6ca7e480b05ce2c449656aaec00ca8052147fb42962602a6a819a1faec5160132dbc17dc454b1989cb5aa2966811f85d64c1082cc8dac120701659fa3d58a01d1b731a48eec6d6f4037eaa52d5704193d8dda6805389a9a7a0cba2b51d2650465ca3c325804be0fd1238fe647426089d95d00f8b135448f316cb5f7e537a001c4864a9ea80f6255009caa787c27759c0e14b94aa9bc81d6f40e8a766cd5525500075000007033a9767c2e977af352c0fd72956efc2ddbdca524802d03e4a353aa3e53a549026f342490c68e125a08a006e7fddfaeac5d2c5a47006c37257b8c0f2342f8a009de461d3549115f8a524039d942f2ac9d72b08ca4806204435ce05ae03e8d1c047c156b43bc3673ff58e0287850657e3ba1df343005dce5018420e798858a00248b68c6bdc2b7f10404346cac36d52d8c6686036d02b79ea6749423f0255f5783faecca8eb82025b364ece0e4630c3f00b809a5631bff180761817cc93ed536cffef9d91c0840d431900040b6e03b9a7bf2ee12e908754700e8cd24ba73a933ed42d9a03b39db678099cffbb0034327aa85de95312a59201b79322f369999e8f402d2da9fb05023a9a7e05b1a509bd6540da3b023169d3af309ee4f68201037cbab321b2f00788a9e81a2da81ace8a005af50a0f22cd468e1140154c1e9528fe8b98311002a80098a247706bbc0dbec5126d78348529b5e8084c3debe02c5d158da12d4c0ebda8b70f6b7f5a7a21adff19c3d0691784c90094a469f2acf2515ab5e172b8000696e7e4489334f05340206c7a6ca28819920082e99469f7e28718227f53037fd82409ee69d97609f89330ae54a89ef51c0457262c3d4507ac9e8190bddd6fce60beb0fc019a81f6b78dd3d16eed368ae064baa47c42129c36fa33a8d1b898d94f5a79a5808e476124930a458fc10097c4a7ee1c16eb1dd5d87bb20341d2eace104a736f47651aa251c85f3e30a65805514aa8ec84cbb3e7fb018a6245cd356a28078e6d4bff9ec7539009857ca62fbb3d41ace72a9803518071d156930e812259ff7edda600882034e3ab05a2b2ac09262bb58a92de24336e9a05ef2500e6df98702b0402e7a14c3600a7faf8886971b600f107ea112007c0cf3f1a0f11a8f7b8ff31b6c0e2a81356016865896b0e0edf6577810cc92555192002dcb8117f0aaba000fdffffb77993ff0a3ee43eb42e58038d0834ed927f72f12c901f0d4a3716bbe3dd76be5818e00ae8002139f67e332c021e47a3adb007777600fc12c45f2df096b8f1409350b3eec910cd574b8e035d53472d6f5dc46f4002d051b3b002fe183e281bb415a6d55b37b10f0c01ebae6204369cceb7e0076fef12f5c704b3bf017b1c8ffe4c254327a00744c93c846c954b0fc700600d74ddf6c3d980d271793f3a5b7c9978490304a31428a3da9db80331a2c366bc9263b711c0f3f3650f07c6551c804578e33ac34ed846f0c01867ef2206efbe931be48048662f174811452a4103692df50d5ed0548eaa381d3ba20a577a110dc032ed7ae4f258202ab6f6e8806ef1603db29b78003d80008800037ffff80005800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23161953896) (instOfNatNat (nat_lit 23161953896))) (@OfNat.ofNat Nat (nat_lit 23165667924) (instOfNatNat (nat_lit 23165667924))) (@OfNat.ofNat Nat (nat_lit 1473552826493215813748567370273035943066735759045198763476721843133801715523779669746029326412733650649720470616099611290118709646927847886041210300190071421781142019187852582211595837152591941835446149426048421518774195142532741661053097987944027093625035442943752973889553399374201862588614041411924182995261194419818062983677536542940200794095758026928418111691824941407721912582061321421769753078988811900330595886409661912190422667498211360020599150491424779008812122229930004836232409174639403474640765675973497814652973310990537572013738012609039732414922824479597381806074014547407878935943272812237129809041413917616368454472564622353111156956434209617613074118703311623595251065075403008256210251866689468041633839523624053559285721345017180328513218349413014630037801398793311295292789619514003239312750881899636571818805469111310791756039834809825907997707399321257125982755643392358090426595141934416406424526182914868739019683060804157335385251932957989406354065946063124185465885514452112257224691229663295914494994989904409811104874997163696724144047966828483986163090676230227619097330586842464297894355556787465619685479293094214292392837771319040484623597013411844721420674361063777650139926740593145593967555073544111801148841849427783605285769273921186026125107095423730967201645461156963311551120321218882672240225114899439884037995653884136496354704629504061295936378492120703718951167713799828472969009014412957765355591237770400916264940792671490993807818576650548492968350879196700879702138505304283977071859696453878171332637038655326330379614236140492838897870610370254334760245006994861172936129790176099572639274928479654646521192027650680290144606369160448653433129182662861209528597109149721771444874866828803886451977642136826379237146818009823045058982621704565659632125339448203625299241836490930841174130372816992159663636125688641850869383007329080107502929780351297257126138967057599203824369423347582781339729357035608994448489973154800630387796559067717325833529913021767238150996247337264385106555659316479916038809596225234217927619848647155570104494170612356267596041547261446828472837846852427061646140311330010934600787636552352437812261515545271633610489207527878086588237764580207913962106368801637367078616706220300799768621233953497876172423921477343879626277614860497854546240348729683489275329847533356848414419894238796386324314435927425240257572013329402583307601018174306649254399618251649813181105790144389719279097277083137725266198982322579687319376349659449212095044408778230429754663904461935356232617033658337296072517126897289929573578568217704463240137878944038947690247391047262188445828688700472345886447061938849920937855829330509894979463105945492522846379384351654203492019390734170290348120322372268314413201066244331762217031064926052602885246423338099535742156775986734793227817305911115452023343838045132192787931901759008947252726366615795922843673222371956464519260088829753665292016633524157855972546182701395590980135650823718160446195405209861528183524451711075223653602809541051548589611052714088934934354343564245495449756942480862837370831333176483689711565619915143162975064450749678045577817746356306637156896576913383110936912426221994863500017156098867533105982380171931263112155579763834084536728266561150862356693810603912937151655832508900554159527517825183383802947967647749) (instOfNatNat (nat_lit 1473552826493215813748567370273035943066735759045198763476721843133801715523779669746029326412733650649720470616099611290118709646927847886041210300190071421781142019187852582211595837152591941835446149426048421518774195142532741661053097987944027093625035442943752973889553399374201862588614041411924182995261194419818062983677536542940200794095758026928418111691824941407721912582061321421769753078988811900330595886409661912190422667498211360020599150491424779008812122229930004836232409174639403474640765675973497814652973310990537572013738012609039732414922824479597381806074014547407878935943272812237129809041413917616368454472564622353111156956434209617613074118703311623595251065075403008256210251866689468041633839523624053559285721345017180328513218349413014630037801398793311295292789619514003239312750881899636571818805469111310791756039834809825907997707399321257125982755643392358090426595141934416406424526182914868739019683060804157335385251932957989406354065946063124185465885514452112257224691229663295914494994989904409811104874997163696724144047966828483986163090676230227619097330586842464297894355556787465619685479293094214292392837771319040484623597013411844721420674361063777650139926740593145593967555073544111801148841849427783605285769273921186026125107095423730967201645461156963311551120321218882672240225114899439884037995653884136496354704629504061295936378492120703718951167713799828472969009014412957765355591237770400916264940792671490993807818576650548492968350879196700879702138505304283977071859696453878171332637038655326330379614236140492838897870610370254334760245006994861172936129790176099572639274928479654646521192027650680290144606369160448653433129182662861209528597109149721771444874866828803886451977642136826379237146818009823045058982621704565659632125339448203625299241836490930841174130372816992159663636125688641850869383007329080107502929780351297257126138967057599203824369423347582781339729357035608994448489973154800630387796559067717325833529913021767238150996247337264385106555659316479916038809596225234217927619848647155570104494170612356267596041547261446828472837846852427061646140311330010934600787636552352437812261515545271633610489207527878086588237764580207913962106368801637367078616706220300799768621233953497876172423921477343879626277614860497854546240348729683489275329847533356848414419894238796386324314435927425240257572013329402583307601018174306649254399618251649813181105790144389719279097277083137725266198982322579687319376349659449212095044408778230429754663904461935356232617033658337296072517126897289929573578568217704463240137878944038947690247391047262188445828688700472345886447061938849920937855829330509894979463105945492522846379384351654203492019390734170290348120322372268314413201066244331762217031064926052602885246423338099535742156775986734793227817305911115452023343838045132192787931901759008947252726366615795922843673222371956464519260088829753665292016633524157855972546182701395590980135650823718160446195405209861528183524451711075223653602809541051548589611052714088934934354343564245495449756942480862837370831333176483689711565619915143162975064450749678045577817746356306637156896576913383110936912426221994863500017156098867533105982380171931263112155579763834084536728266561150862356693810603912937151655832508900554159527517825183383802947967647749)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece528_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece528_q852_oai
