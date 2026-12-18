-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece343_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:05.732482+00:00
-- url     : https://prove2.me/submissions/3305eb40-8dea-4550-8246-6258564f69d7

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
private theorem piece343_q852_oai : Chunk 11471853848 11473667232 :=
  certify 0x15ac2084469723749386048861359ff75dba9e3140120360906dbf65dc80284fc056ac6c05b901a5485c6d14a4eb5d8171056af753e98c32fc03aa90bf199b0967a876068809d4f86da09942fb8f84817e4be45aa007c18a0054ac1a1f427579430743440cc6586a53e5ee25c7ea28072b196a4315bc100d39f5667cb213db80b0ecfac7d83657b2fc0528cef1a072689de99ae68063fc896b45f8240c4102602978a9f143843ab1920126a1ddfbfff888bb0141807d2ea8b1c56abc28f511712a48ab4d8cbe6806f089712d54306b7505d510301c45a07fe9a0db778a569afbe0799bc5eb1c016ccff9de4ac8df6cd90e880ca048ab0883f8edbace1c6dec50419bbe786004f8956890a9b9e3bf003b9814cf369afb28d7eda204fcbcfb92b471ad3a3b917beb1aa2778145a480b47f935f604fab16fc012c3bf0b6741b06685209e0747a1ea0bf6e0ed39246d3aa56547e434896480d13b9c729e1bdf9bd00a9078ef1567366e0ae381cf67e1ae043318f2fc08002e80007a17ec2220a0b572196d96033230876618d8881a3ad34050003e7f82994a854d796034d2b6fb89dab558f40c10ae67eeb200d8ec78e01fd01644b04b1e02c71400cac66f0ee167e91de280c8eca6d8a80a70d5c103c7fd255f6b2faa2b8206e63706f95c468d0bf02b5a5c53cb8196e135f25817e00c563288c6786fc02e892edf0c4414f257e48004f63a4afc66d3aec06cd6e7177d0d2453d8601ea9b69d3d360d4e40584424d9edd4c43f7466681d4293c61e278c9eb4100ab8e72ff6be70e83c99206333cc109591bcf1bf00c9978db0d7f3cabe3a3806362520e3e5decb904c718a75b07cf1b428e01511b414bdd7378e745bb4400aacbb841bfb95a731428bbbd6b182de6f0c026860ad46b3e612ea6973b7ee81c842430ac46d626ebf6624c6898f04043de2366816e26cedfa1d139310c500e57f4260358c29cecc9e7aa07504f5d69d6a378008680006808f2f18ff0bbe7f5dd960600b45f462083d8fa354b005b02a9fae36c020238a06391e32516e693107b140b4027908f14265af362812539fab43e94e3c4511c067f017a4de0d2254168e01a97da57a524f60e93f240e9a569cca91efc08e0810fe6446bec18c1cfe3c9013f154247d6eff2f418a0133820c4334b1ae9cb1409c1b319cd81700cfa68e018c20b64b396717fbc301c6d6b327e66d3d758206a14eefecbf0a167b040cf51feb8bcbf371c60806eff0e281055e064c10202617c72919b68066180b2414491b1087bffc103fc9ad2d7c6412315f81f02def5382e493b6fc0f5f8228cc69bd681047960533b87a91961dd4e2b140d0eec0fc8c2cb0009ee4819c423a1d809a642ec0a477081fee2df861e81350b2dcf4c8a0cc0606030302c0dc7c3b571416c782001a03735f19b20ee406964faca8c967e87222480a8364bac564bef2ec030872ce1a090ee36ee280eab0802f98ccfcebd0218ee0eef215b36a031d82f39b274f57ee032402bbd1b02578c17db1d9c85ac80537f446929ad60dbd239ea2a955cca5f15f8e067bb766f7b1e89daf403989b8ab3db4648b3acc688092da3de7eadbb0e927efc8e6bb7aba66e1e580a48a392390dc4e4941008f698f34c082832f29afe981e96c12fdb0144cbbfcc739d4981a056dad64811a49ba3d4518b2b90099e15f593bbc116dfb131aa0170ea5f52e31d2d3a8008680017800098000580002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11471853848) (instOfNatNat (nat_lit 11471853848))) (@OfNat.ofNat Nat (nat_lit 11473667232) (instOfNatNat (nat_lit 11473667232))) (@OfNat.ofNat Nat (nat_lit 357654271801552662639624033497261719075466361160698795221179181903506149375112735769686065223682358442130237081862539013611623180561099658351982870668287614532114011150125338603920839462655975566564563745505705297203371976468001964795732860802779565940131727287314905719837295542828243351048330362752585131204984206020002498018775503104719970597975305219454181940217338109079457738949466557558167935853489213273297887944621918801416507961037655461099624759826091553723810201654789013665965162404368803580757974457377301745904362172032815846237703011313888748277174237144245034324147099813691705537941318069796036273257220343428408374456136126679479097065727290478474584772012644097244154350716146038562057453006794116426906367914130771490230425912377555566158512995623504890856782944392540172964546431278186123608257469246916591235955785290019839932941854801301579865663809262798689249397918956709007342893113949727181487367966697221612970498419646642988646478949201021555990941885200495107157218591614452203181837554537423847386753221995612565512697361179420298534389050913464972683767692337807428980294142792953715610455552756784292211760413479559678611586117257966976719253209021432521683017511685645831345804902566209967630617101916441183203114132463760130945961394170948860837577942826023362920297286054609200135798514023148373428052377728313765981651738422086684223440574942120956280757538659230789443711315040914122305510253505992054129565061416903522203846640137530628690598367256275751070048204290164987579576581863384770066097960259069650325676306846854385274265479303158792367780713039562421063015547173009171477731505677975143478682898369102791455083914047478571568380696618445972289009671368133692848614446433756758638313457303094357675453568696046384822942601387109061744791415518775642148340454775236561158721512512718814909672112244493135332722916269470032854793251552435970396544107653323670731263076074875115261835589141979415024692056013038248549792199660611235928927748472423883774504834809172628689621756885850159469821450591302643392449955007524497782245130395067174335350938184451911644326721169290088350841298270959291889139399362687373454545241489042343217438318464361225924270740429260416990131969178609815867130988675262078812398837099537427333209827436940148759219905450938759021134127396859832487433119297588079498791024489337269815666869848394439784434037208714114737855449606405065481177138622638415066944118082992871585349126562019186756014137398691001105924808039268973189440775950015086137684766722317895624685505900669694121101177451803478675160568542242539332322626194239410964987853583221079136527076362160864322146852192141015948055245960672928630845056542483708185766313900369846439802575213258482702476564378180802344965418618339463111971922299446547855054930041715075103901130346425008795903579048742837678359176222949787943603025881904456668254284272810366278945841963248240469949905809099109327329121860885397070976275387142285261336276877443074) (instOfNatNat (nat_lit 357654271801552662639624033497261719075466361160698795221179181903506149375112735769686065223682358442130237081862539013611623180561099658351982870668287614532114011150125338603920839462655975566564563745505705297203371976468001964795732860802779565940131727287314905719837295542828243351048330362752585131204984206020002498018775503104719970597975305219454181940217338109079457738949466557558167935853489213273297887944621918801416507961037655461099624759826091553723810201654789013665965162404368803580757974457377301745904362172032815846237703011313888748277174237144245034324147099813691705537941318069796036273257220343428408374456136126679479097065727290478474584772012644097244154350716146038562057453006794116426906367914130771490230425912377555566158512995623504890856782944392540172964546431278186123608257469246916591235955785290019839932941854801301579865663809262798689249397918956709007342893113949727181487367966697221612970498419646642988646478949201021555990941885200495107157218591614452203181837554537423847386753221995612565512697361179420298534389050913464972683767692337807428980294142792953715610455552756784292211760413479559678611586117257966976719253209021432521683017511685645831345804902566209967630617101916441183203114132463760130945961394170948860837577942826023362920297286054609200135798514023148373428052377728313765981651738422086684223440574942120956280757538659230789443711315040914122305510253505992054129565061416903522203846640137530628690598367256275751070048204290164987579576581863384770066097960259069650325676306846854385274265479303158792367780713039562421063015547173009171477731505677975143478682898369102791455083914047478571568380696618445972289009671368133692848614446433756758638313457303094357675453568696046384822942601387109061744791415518775642148340454775236561158721512512718814909672112244493135332722916269470032854793251552435970396544107653323670731263076074875115261835589141979415024692056013038248549792199660611235928927748472423883774504834809172628689621756885850159469821450591302643392449955007524497782245130395067174335350938184451911644326721169290088350841298270959291889139399362687373454545241489042343217438318464361225924270740429260416990131969178609815867130988675262078812398837099537427333209827436940148759219905450938759021134127396859832487433119297588079498791024489337269815666869848394439784434037208714114737855449606405065481177138622638415066944118082992871585349126562019186756014137398691001105924808039268973189440775950015086137684766722317895624685505900669694121101177451803478675160568542242539332322626194239410964987853583221079136527076362160864322146852192141015948055245960672928630845056542483708185766313900369846439802575213258482702476564378180802344965418618339463111971922299446547855054930041715075103901130346425008795903579048742837678359176222949787943603025881904456668254284272810366278945841963248240469949905809099109327329121860885397070976275387142285261336276877443074)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece343_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece343_q852_oai
