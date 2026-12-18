-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece299_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:35.584847+00:00
-- url     : https://prove2.me/submissions/e2c2545e-ecd8-48e8-accd-04a816207acb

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
private theorem piece299_q852_oai : Chunk 7720086488 7721263500 :=
  certify 0xe36d39bc3fa510fbb01bf07124dd00c2c98439200dc1b4487b4341ae403c1607d7a69d17053860696cb40e7230104be3c5abb4307d4b4d63aa05af6f36a957f34ae3f2797e78fb24636602f627ac228f757119314030c50063b8d414b0fe1d6ea80ed4c3e5032397adbddbdd77fb6b7acff7600c8f8f84216570876758cf01498eb5d177cbd771f1a36d86051949715510c96d702d12244afb2f875b7cdc26f89f5d787edf0f573c01141d53741da1a829f1c6ea80513bbd0c3f7b2cbf22e1868943a6cb26608011fd6f42196e714d9d2534c0bb7e96d4a7e22da7d81de5ca963cff6b6c9c90096a0ada913a88dfcf5d5feb803be7e8c3a71ab6dbb508438e165492ecfc27668072cec39a62f3f5b0c10013a6b3df32d16c0f632969811422deb50f708b4f21ed87e2d2a11b35fa4658016c01ebe295854ff3b301b5c0394091936125f65d9de719b7f0612ef895c7008b6051f072459b8b519201a1907ec93a156d3a5f7a8a63aac8f1f5aa19601a2620f54a718d9d18233402e36714a76e2c5a7489846e47ef2a63947fc901217faa178dabfe17a01fd8be21fd25e2fdc46653540de92f5a620dab65cae537b60ca92877bac324039bfd0b67c966a537e0120ffd5a827fecf415d33407233014fdf40587460e4f6a53af0b2dc30c03b8d8fba249731c102235a60101b24fb0a93957fdf87aae91a0709860169b3e83549a7e1af241b440c9c5839c5169365b9d44213eb20e14f105c700e0b1f65680653886767c48ed80d3b5958dd72abf987cd001d2f43cbe0e2807eaae96a4a4f350bd005cd03f17f9d6ba4e9eee7800c16c24b311ab0e14180a0c0505fd30bf05959a3ca5aec3007a52c63832c9c17ade39a03520ad532bfdeb2d4bdcaceca0fd61ad5f806def7b122f8ff133a4f51d50065f6981ef91d771e2d6eb42d2d2e7a41432c02b829c5eb0b8e123186017dbc9d4ad1f953e0ccccf004052f40104759af12cbef448f6a9534c300ba8609cea08db797e1806b16f90a4ab1baa90f8e6276c052ed8da0631d365f9f55672fe48c23667f1d3440be98374ab257d86a8906a60355c0666e30b2c0c043a1e99308d230386017122c897f846b4541519f8db03f4381657f50be971f864dee9287c9736c28b07d301bd83baf1c79d7709868c7c2dd0c999fff1c03251cd2b856523e9b860165322ed64570e0762acb018fed85b6033d61ac0020c0005c006540004bb2b0161ceb96830c82f340630944c83f11d2a175da6809cb002c0c9887421d0c082a139d80e7280077279606375a389593bf08517140602aa249dfe816c99c8e02eb95ba4b44a43c640c700f09b5609db07790758a046956aadd8da55a501140800c980067800098000580002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7720086488) (instOfNatNat (nat_lit 7720086488))) (@OfNat.ofNat Nat (nat_lit 7721263500) (instOfNatNat (nat_lit 7721263500))) (@OfNat.ofNat Nat (nat_lit 523030504708559367719705369638935337773397239786718046342515362148258768370295062104310602751149394535838714288847899431876273768535031889167952465295284462453203981864430262656491705482309256073033698783323645699575071468955836519003614773820176928774360532346453460819360885687827065836914719502784830945445529219097920942423883552154426248532087411783361030177879915305276434645940236149677378497657159509118930478061879031147612009839208341464729890705491492150971532370731746692230261430589511817792127742563776108487680434498189687012891868543606455117064015881935907085421167619959302353055026673456193387311289659705402406330129965344420310620765493892333596926416015881478884018446552614279658075341870126999144674077461615686221315396242190497369895056123325320475268962060338930818035210265636009756827834330437742913404698182882259850971011714451328746328926670764826687492565640789964933375928316751188266011579986200812817939783097108100944997932928483117802159536810850072122093011174422448488961897521067968992704157593508662343560935693771995107734953889844801269497582846741306288354153556239560729491742070876542421676880770275615338300783816455641537102882652383282393833744236972827096106342675409118531718290069224429245813724402422359449777244180897982972096801951053767483520856738525636323853817178511769842114785250609253640625393013867865523323940641177895472760772690426455637810096634944555595247471883304871587201391549087383476382788248715101061110193162044054423581216026574944261885231713713618191843547267121725818202145573915446014253962608496416375703336213158688017273651327131839025230977314873615147756638289568052471689631969598856725152916273644908492397943705425992731956223273318614470843710078923840097451013989448988883119993792286851394608398016913928728713353015893457036330341517805404779422279733470022301889771019616940174826135439524588747251243214693336419487293130033988431989275779066508869783869826299293192830583008067101381780569233610443358943410341376058778826659126927419956088948226621993548473163088214467181083970898297125850627903157717494047470510765740811389774349304196513720785117569399549232642485291841248409680054653166868163885341411681332822267838114129301897659132847006746441025458475909556932469395545116007263916672328358257902694882758830499858398248196064511741107258056736823459236919022602829062199976656897) (instOfNatNat (nat_lit 523030504708559367719705369638935337773397239786718046342515362148258768370295062104310602751149394535838714288847899431876273768535031889167952465295284462453203981864430262656491705482309256073033698783323645699575071468955836519003614773820176928774360532346453460819360885687827065836914719502784830945445529219097920942423883552154426248532087411783361030177879915305276434645940236149677378497657159509118930478061879031147612009839208341464729890705491492150971532370731746692230261430589511817792127742563776108487680434498189687012891868543606455117064015881935907085421167619959302353055026673456193387311289659705402406330129965344420310620765493892333596926416015881478884018446552614279658075341870126999144674077461615686221315396242190497369895056123325320475268962060338930818035210265636009756827834330437742913404698182882259850971011714451328746328926670764826687492565640789964933375928316751188266011579986200812817939783097108100944997932928483117802159536810850072122093011174422448488961897521067968992704157593508662343560935693771995107734953889844801269497582846741306288354153556239560729491742070876542421676880770275615338300783816455641537102882652383282393833744236972827096106342675409118531718290069224429245813724402422359449777244180897982972096801951053767483520856738525636323853817178511769842114785250609253640625393013867865523323940641177895472760772690426455637810096634944555595247471883304871587201391549087383476382788248715101061110193162044054423581216026574944261885231713713618191843547267121725818202145573915446014253962608496416375703336213158688017273651327131839025230977314873615147756638289568052471689631969598856725152916273644908492397943705425992731956223273318614470843710078923840097451013989448988883119993792286851394608398016913928728713353015893457036330341517805404779422279733470022301889771019616940174826135439524588747251243214693336419487293130033988431989275779066508869783869826299293192830583008067101381780569233610443358943410341376058778826659126927419956088948226621993548473163088214467181083970898297125850627903157717494047470510765740811389774349304196513720785117569399549232642485291841248409680054653166868163885341411681332822267838114129301897659132847006746441025458475909556932469395545116007263916672328358257902694882758830499858398248196064511741107258056736823459236919022602829062199976656897)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece299_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece299_q852_oai
