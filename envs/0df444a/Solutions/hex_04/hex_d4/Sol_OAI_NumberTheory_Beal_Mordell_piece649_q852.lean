-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece649_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:47.837398+00:00
-- url     : https://prove2.me/submissions/faae0d79-ae14-454d-a1e7-f62cf909d579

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
private theorem piece649_q852_oai : Chunk 34873674948 34892628584 :=
  certify 0x586ffad35c0e09341a8a06f5077e5daa2dee7bf00bc62af2fa7b965b804e4bb5a4a7d5b55bd031094c39c1600ca4d82040019c000d1d2118938176b5b0a3c70376b66236e209b95c9d92060d6e599174ed415ef1403485ac0a8c90dccde809322e90962ee98155c50014a9a6772143d2fca180afaa0f77c8ec6ec850c02ecd0bb5dd263527600879462cdc9ca017bf00600a07d34ed82045f80510bdff541936086c1006fe9d56fa82a563df8037e20ebf60093426c102d94293c63ed49e9df80103d4e0ad11757fb69c9011657b2328b52fb720721538230de54d04103240800408001887d60ee1a3cf2b6c59b96017ab2099d9d0ea0e0dc70028dd8402006a97bf3e38065ba480f58ffd62dec50314efa1547f455fd461801db245869c4d0480f0c01a5821d48802577c58601e30543365ca1012f8f2401412614d8ddcdb007e030bf41f73a9d0b6e408003f800155e3a1e5e7eaafb17c6280c0c03c0b4b9835c6bf9880f96016203d194006fbb6e9f2407edd7bc6917a76f76073b191c1a8c0efbf8c3018373b6ad9ab6ff5ee18039d63b36eafea237611c02d73bed67cb8bd25e805c8638145b6df8f3b0c003b58ff3ca74a8d97e015c8ac55087da43c8c301f0c2eb3e53440e97a027a5a660f40b36fa043009d8e0649a52471b7a02b856431be1810f30f92404448d47bd19e998d7e01d893a5c2971b7d5b040c05ee4d59a549bdc81157fe575ecbdad4f30c017628f54c9d55c77601e3d63980ab878ba3f47035f1ea3b1e9154c72028302c319de1e94fe43d7a022b3847074cb9b63ec3014180a0bd50600d632db83be24ad3e506001780c1e1a053eb6f8437580c8b40644afea37516d80bed48ae9f462c1b8fa000f60004fe2732556f54bac4d0aa5806a38f853d750d9ed1c5000746d94e723df913da3804cb9e387aa72ac7370c001b340ff88eb250ae7648056d21376e94a7b8efc02358f07a459d73b9498e016587cc5593731904fc702a504c0fbabff787ce1805f84afd7f58cf6608bc9ef5c0ddaa6c30426790dc7e1c30ccc47ee4cd1ad720b550089c39ac0827869b7d036a5ca56d3bb102000f20004447576298ad2ff7503de58076b91279fb68660c1b1c01c9a7474d8b3891d986028ff54b4df1840dec06cb01466293920967b222b7e580c55cd873b4ece69cfc049ffd70a54b4e0a4ee28019730c2a5fbbaedc016c0d93c728b4ddbde28138617a3bec204c4eb0c004a198124421a5d760181d7ba6f393a77d9040d9dcc6378371867b6081be7a45dd1b8925c9c100487ce58869dac565f800883178c57f337aeabc9009391815cfa3cfb97a018f54a8145a3b8139e5240968a3bbbda325254608060500f63e7bd6e756ddb7e7c0d23782cd1c42105f2c0fb999be67ee1ccb7601d43bb001155579271239bf6402d343fdc509fb76dda57147389681a6817e724030e9e8841b3730e360804c45d05a1cd94ad3b8840d5017540adcf04f75973000750001ddf08473fa8b49b0d8e52c0eb61109c1c7c91db6e8e05eaa1dd79dda4303491400a5edf70a77b8765e80ae6727bd516d1cb9005db5cbad28de08cf8207591ade6a66803fdbf0249f4baea58821ecdf81d4a60f9381ceed904f1c02c1cb2f07bd3c1f1848e0636ac900041472ee4018cc0d23b23b48cdcf9960452f909f85f43b2e8fd09b71b2030909fb3f67802daeecd3d5a466b244500e814800effca14a2d2cc33b20122169d24b45ef83af8565edabcbd4fd7b978a00c25520e6710aede000e200030ff9d9be7aca244b1e839a00bdd93ce2e58a0e015d2402f1747b6faed393b358e01a6d1fc3d81b00df88c701c84c3b2e636f8d258a380c0c0edbb5af4ce76c41fe081068cfa3f421eee4bd0193ee66a9e7a512db21809eff37db7ef97fb900d96484ea921090e9820411d0921d6b1538e977240800358001b800108000780008800068000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34873674948) (instOfNatNat (nat_lit 34873674948))) (@OfNat.ofNat Nat (nat_lit 34892628584) (instOfNatNat (nat_lit 34892628584))) (@OfNat.ofNat Nat (nat_lit 124436404511966065549909065675018283010928762622470976927796093104879336997534939363583786844498494410070489959176123654736824270288930605617365583986318502221033964918596311473292644659125980774759995558725808296996063828479804901930208195145917018970789054694962612460846651419646040263606724521710344415911185351857594403021337689595162664314679872117269548649600333627194566418029629908506158721565494928937342479798914690749401622407865169364732117476901066113167855991434227014423052281796794207131677745046460057148730023225148703036748275872396738018557384201273214670225991688054385200302164596863914420695978961316819046644290050397794552779969498096790913723050188331642394196426487894815302626377274038031586536101333036661108994241307186174209151464271739658138153690276065716234125454094490374274808306985365547058987130751593111161920214650588608763948857783708687305416164201534255030423912861880779494319551319628237646486121963347938240655757329602891697115997739031955472130417434792634205520417399833401224947426426882877151794389576661100449571708225923024364151569697473531417381495380980127285740307491791684973893582604535875980771697821075485995057636338789456989927455838144622877738281048268692700161889428043336768876268407954543928650726930857722599688621013142622826601576444025111448997887158146845837744684774723138878742122745253092087963056886256389023252973396197630825836294654232915720811777418188502457577712904915947167522067092467610051889812391154223283332149074755311143778261537930846011362905002710602329183612015334813288238454980540466125040858699389287745021405683386656814903940178612953451614407367568171315155206183078004101795151126425725520989818032748420700888957506188751003726172456116378609246958204269944249349599793015500643425676014252326159036865518955943446814870901265501992966625581902670913362947996093724572881011267105454980001603069517774330335232898024162419502140036127880814343238382517863762181949611897142195311652737241004518560447655026406858248325599716352098347649464924747383805829332416768256598948526656135779585715144864299676603279229918493828446115976077721799086074549743116903609857587093869150206251126416033298038620440315308232912442439467685987897341231321286515676103020878168813974140334332526959129023291483970486541682520264617768093382618158334283286395456058793525886356595458375000960775764378412698123843042985562374261124395669789801779796016111045969477257607174682707274483682425172523126626777773572825169411986148825056215676858286715193434586196693017773463757602173680339409554532751089996409890660949716872335062112352427439403488065665397725552137693652617125486709160482178056949145642351658380314501686366745256067815497510569110817210563452088727178620722100170416454023262116032033386514713305843552357760385568989334465735800261214316097656029679506642788717504937176348243222981196824749671284212049877052469662564248708577506446214574128542113081957709717085287918000269866334086646588004346605662528708313984295215221403525951314095892982991982064849695159593749318707961183405513327930967036631162650908707788478104312216268033299060101969330416414702856433774534534539053317941144580279835259395840280232955427430127210978560799159014575954947246920249466404961029658184678101941141996755937343828048593789555528432664480210345703636142137480666801415523865722888) (instOfNatNat (nat_lit 124436404511966065549909065675018283010928762622470976927796093104879336997534939363583786844498494410070489959176123654736824270288930605617365583986318502221033964918596311473292644659125980774759995558725808296996063828479804901930208195145917018970789054694962612460846651419646040263606724521710344415911185351857594403021337689595162664314679872117269548649600333627194566418029629908506158721565494928937342479798914690749401622407865169364732117476901066113167855991434227014423052281796794207131677745046460057148730023225148703036748275872396738018557384201273214670225991688054385200302164596863914420695978961316819046644290050397794552779969498096790913723050188331642394196426487894815302626377274038031586536101333036661108994241307186174209151464271739658138153690276065716234125454094490374274808306985365547058987130751593111161920214650588608763948857783708687305416164201534255030423912861880779494319551319628237646486121963347938240655757329602891697115997739031955472130417434792634205520417399833401224947426426882877151794389576661100449571708225923024364151569697473531417381495380980127285740307491791684973893582604535875980771697821075485995057636338789456989927455838144622877738281048268692700161889428043336768876268407954543928650726930857722599688621013142622826601576444025111448997887158146845837744684774723138878742122745253092087963056886256389023252973396197630825836294654232915720811777418188502457577712904915947167522067092467610051889812391154223283332149074755311143778261537930846011362905002710602329183612015334813288238454980540466125040858699389287745021405683386656814903940178612953451614407367568171315155206183078004101795151126425725520989818032748420700888957506188751003726172456116378609246958204269944249349599793015500643425676014252326159036865518955943446814870901265501992966625581902670913362947996093724572881011267105454980001603069517774330335232898024162419502140036127880814343238382517863762181949611897142195311652737241004518560447655026406858248325599716352098347649464924747383805829332416768256598948526656135779585715144864299676603279229918493828446115976077721799086074549743116903609857587093869150206251126416033298038620440315308232912442439467685987897341231321286515676103020878168813974140334332526959129023291483970486541682520264617768093382618158334283286395456058793525886356595458375000960775764378412698123843042985562374261124395669789801779796016111045969477257607174682707274483682425172523126626777773572825169411986148825056215676858286715193434586196693017773463757602173680339409554532751089996409890660949716872335062112352427439403488065665397725552137693652617125486709160482178056949145642351658380314501686366745256067815497510569110817210563452088727178620722100170416454023262116032033386514713305843552357760385568989334465735800261214316097656029679506642788717504937176348243222981196824749671284212049877052469662564248708577506446214574128542113081957709717085287918000269866334086646588004346605662528708313984295215221403525951314095892982991982064849695159593749318707961183405513327930967036631162650908707788478104312216268033299060101969330416414702856433774534534539053317941144580279835259395840280232955427430127210978560799159014575954947246920249466404961029658184678101941141996755937343828048593789555528432664480210345703636142137480666801415523865722888)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece649_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece649_q852_oai
