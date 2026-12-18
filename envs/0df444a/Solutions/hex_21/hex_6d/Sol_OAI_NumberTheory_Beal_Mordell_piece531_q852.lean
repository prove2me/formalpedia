-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece531_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:52.317911+00:00
-- url     : https://prove2.me/submissions/74cfe7b2-cb63-4259-ba8a-80a5656c4a22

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
private theorem piece531_q852_oai : Chunk 23174553264 23178176480 :=
  certify 0x2c4c6ad79cd52fa6527d2c0642cc87f035515c26679601692ca28b7b597f6bf00eeede0fc5c44b1fe92380555ed2d2d2078239028318a2f11851c061742580568d148decdad00d5dc18d4eea92289f8035200ca670041d03d00b95a4c58ec18f33cef9201ac2c473879e9a553f001a5c8a936f4d925f173aa20280d0278e7866cd3f3b4a6e2a4cd4a81c8098429cfa643cb7ec6450390040a587fb6f1b8088500ef7c734b9574100fabf6811c2a4bcf4f22ea207ff2eddb14334cb6f5ea06071f4d1e81f9f8050111bfc14ab5b4aaff7c756c035ff34dde142ebe75f2e06054d50b86be3711334037d9b3452e6a769fcd6a6e2c810e599330c1633cdbe786765467391396c61ba68024450f0515a0466b41000d54eb6ca4eecfa5fe9200bfc1bd01144c9e4b04050600dadda1aebc4eb2ee545b30f61a2f205d9125801c2154e7085ddb5001d42f32367798864e59203810f5cfc08302caf4001a077b8d7b90369ba29a8803367014aae0332dbb193a1e3ad44c9b99828e0176f5fc2f7b3d6d3b008f58d30c569d0244862ea20375742b112fe932e809b4968e4bebd0745e3806fccd5af4d00a498fc00f891ccf4535a04a18c68eae07b5e3124e904d32f20fe1ecc2752367b6f09201ed9d523f47319d83d882154048477ab669a8c1a750004f0001ca0c362e9c49e42a93df2c06eea0a0dd5344603a356680701a6df32c14e16d1a12c0d67cb5a11415782d988e07f5a3d58aa32ae987247004eaa8427bce6203f56381c4f908f6894cbcd0ac500d719a2596034534e06380a2dba29b647c791db0c061c4610e60a1419b48600f79ca9406c00e55f04012f76db746c20319608053fea4a3e2fcdc9dfdc9039ef06172e454859d81b559fce6d77cf1b7d1490032837983d6a6d777a051521bb3e35e98eda4b240ca608d7edf61e641e809be858dc5f5dfc3bd71c03cb1e632055155509e2805d3a75ccadab109030c021256363e4219dbca01c1a601056454d9a0a6e36f8cc7a369a966dcd616865802effbe75cbb2b038f4ed1b24afd51342e70202780257eb10cfed1170970df275c00790328d2938956dd9fa6e3dbf731147cd6724003bcf1946eb8ee137e005fcd4778e78641d33bf2f5403b276e9cbd341874e555a1c8ffcf9f62611c05fca410316423a55e80576fb6b88d638120b7f4d027d968d5e944b61db3ad02424c6768c773c700b3a4a56d0885a5d7a00235123875dd261793d3b4401f2268c14b82465bbfae2a1ce8a021280b140356e7b600f847d776040026400063e9983cb9e3edab3d11401a05595337e13de89aa9601c7a42eb4d9f402307140574199e4fd40a5f17228077a7c2f409ae6a35ab92c025177e9b1916f03e70a480b5d1b56359ce0e8b9ec901b3f576cf825a279721806ad3b367a65bacee04c903e9405db9d5eaac740a38104582c0ef0ea3800c450083c12e3f56d7d29d807576ae96bae74039025df87cf36cb45dca82007903d77ff390d489514036cdd78949bc59a27e06501ccf6d0be6c7037140c4035e899d37ac247e00b3ada3e25fdd2edf040c2fabb129e2e7239e815dca71dfa2f645904100a0608b78e35aa087a0164bbde7ead3c3edd040900a69cb0ffaa68a4209607a674901d7a0d7c93914085f37efe4e343b47600578685315959e4f33d240635730ab8985f4027e008a37a676e8458bb4714038ee08e2e3407f17601562bf6ce80adaf5404700de5b10b3b056041d8082f2353479b548eec031162d6e6876f3f760600e329ef1794aea64301084602f3904e7d95f8021151de262b08b8e5cb8d10070897edcd8c561f0d99f3a973d33b9cf4047a3e596f413a895786004e3b9149a6593dec0ea66d701537037df077bd97b3a7c0524b629bd50511c011e04665ddf71266208002101ad972eea9bfd4efc550012759d8a261a19779d4f107c7cbcfa4746bcd00ea20ed471e677f35a1803ac464bfcf919bc969377b5c02127f9fce9ba266dd814889df0505127cef924027a2582599eb8fe70843cb2c8075f9cd8ab322cec95bbdb3ddbe96de00638078ff6a3ac7ec4d1cfc08004b800128000a8000680005800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23174553264) (instOfNatNat (nat_lit 23174553264))) (@OfNat.ofNat Nat (nat_lit 23178176480) (instOfNatNat (nat_lit 23178176480))) (@OfNat.ofNat Nat (nat_lit 92286295627507128515754894837213457786703328189568988301467755818995771181494961882454179833875680098832013491318993866000032727678478100516055120775124462521996472627427201753467350744370033580934229740945195967530976189717872040611912737397097615566116450293667243437961261974039689830088093848905976255603728962656681502896215339646134203448048613406002521599791572622156324969676688922309776595261342029845929078620224151831509343636650021424768497273899616109461030718882354178724019408111582899536648637630593021823661931788461208082181064762378536176619369877206207952532272826995187300495622155115696623994476480292816937175740101103025610289247192978009747965811723138696118484156980605058961872026445219425916689814108873430348748498181741012676529150959467982185345344025062827429082382075228550705535253404262998779164486773218230530829191752890862773073869718216888470292852049994552365728923116224553422380273942722958197769129295498328598272874232838988234374569525121865810224667405747925897110541613482297943107760761245831757018892550214836215935233573058340242359177905627055208174499011672647367085091675332666931804377150778043275357820925288519575197329265448791363339132522407619443439148880717256032801181580607692372464504677626627020114673239580626320409440689516330172478163404044307692328281634264088576541995168475766279583171857675939552933181769962841197689778208420244297476947298978264655977162279639365967645172333429032228866241371543045257999619371076572258255818331773810489611179746140155646172346068294012396491750628629544133379357845516454242674614636701716818760725981883034150437739612609635320277152546844324508180872747544457526202159886050407043042554781160452942749770204515511670793711170217866738609713399018202686428680861277433749742620344892448123275334922132997848893711840781296139557113291805316806768431244350159637803045902413993680684018970799879188002981701846434813878074822190308453180363234661491416908073455612326212845436986813961252563173583366196136721301299050250067449121422881245126742199843024003747227089663299679085126935383431973063581636293145855849145584408068133827396387136833652663066907475528357312049378145929938766174125280614784374841971244048536148784968321162746077753701911389911186577952604649737878579880681872486066045816121645920822361915734703807448264804183917791998688522549283940740456966360683189539071515536355796470190794603542908369438519587609616739766325701003251040699829504310381433543061565557487917376368493958828882999552453442200230557546130927883714439184204298454402973000069740945949796204420408742160262717693817843754264976118016817808754584411008581972358701219924042684098131149844487057325767620882518802676150723164740679693149533918339246507223309739086658492844483483255363962434442893342227501643774959747262900681499164988256730804003098860041787884558289352149175345159826135864253965282278320509975557982722158591638908542004668761184248507804391281299449157650142197534219211259370614728038327557165609138167676187083679012721990939741873795963553230065002038215309436853266384757410958153940309176605390767896205390012133095030679014583326608419515043636187159358650709703822519617028443089056360544090887875106222299146905823013849511793712138115364681687744181030528722958870780665630544882794083983004653009346386418995962743209589896583563273369887343162414578610724082801825374123364551928654662375406688927499948969097863972121021641694851768357969539737470544076579232752045103592713264242435280469349408143144591695522356006156336408594121907626080001918688745643564335109) (instOfNatNat (nat_lit 92286295627507128515754894837213457786703328189568988301467755818995771181494961882454179833875680098832013491318993866000032727678478100516055120775124462521996472627427201753467350744370033580934229740945195967530976189717872040611912737397097615566116450293667243437961261974039689830088093848905976255603728962656681502896215339646134203448048613406002521599791572622156324969676688922309776595261342029845929078620224151831509343636650021424768497273899616109461030718882354178724019408111582899536648637630593021823661931788461208082181064762378536176619369877206207952532272826995187300495622155115696623994476480292816937175740101103025610289247192978009747965811723138696118484156980605058961872026445219425916689814108873430348748498181741012676529150959467982185345344025062827429082382075228550705535253404262998779164486773218230530829191752890862773073869718216888470292852049994552365728923116224553422380273942722958197769129295498328598272874232838988234374569525121865810224667405747925897110541613482297943107760761245831757018892550214836215935233573058340242359177905627055208174499011672647367085091675332666931804377150778043275357820925288519575197329265448791363339132522407619443439148880717256032801181580607692372464504677626627020114673239580626320409440689516330172478163404044307692328281634264088576541995168475766279583171857675939552933181769962841197689778208420244297476947298978264655977162279639365967645172333429032228866241371543045257999619371076572258255818331773810489611179746140155646172346068294012396491750628629544133379357845516454242674614636701716818760725981883034150437739612609635320277152546844324508180872747544457526202159886050407043042554781160452942749770204515511670793711170217866738609713399018202686428680861277433749742620344892448123275334922132997848893711840781296139557113291805316806768431244350159637803045902413993680684018970799879188002981701846434813878074822190308453180363234661491416908073455612326212845436986813961252563173583366196136721301299050250067449121422881245126742199843024003747227089663299679085126935383431973063581636293145855849145584408068133827396387136833652663066907475528357312049378145929938766174125280614784374841971244048536148784968321162746077753701911389911186577952604649737878579880681872486066045816121645920822361915734703807448264804183917791998688522549283940740456966360683189539071515536355796470190794603542908369438519587609616739766325701003251040699829504310381433543061565557487917376368493958828882999552453442200230557546130927883714439184204298454402973000069740945949796204420408742160262717693817843754264976118016817808754584411008581972358701219924042684098131149844487057325767620882518802676150723164740679693149533918339246507223309739086658492844483483255363962434442893342227501643774959747262900681499164988256730804003098860041787884558289352149175345159826135864253965282278320509975557982722158591638908542004668761184248507804391281299449157650142197534219211259370614728038327557165609138167676187083679012721990939741873795963553230065002038215309436853266384757410958153940309176605390767896205390012133095030679014583326608419515043636187159358650709703822519617028443089056360544090887875106222299146905823013849511793712138115364681687744181030528722958870780665630544882794083983004653009346386418995962743209589896583563273369887343162414578610724082801825374123364551928654662375406688927499948969097863972121021641694851768357969539737470544076579232752045103592713264242435280469349408143144591695522356006156336408594121907626080001918688745643564335109)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece531_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece531_q852_oai
