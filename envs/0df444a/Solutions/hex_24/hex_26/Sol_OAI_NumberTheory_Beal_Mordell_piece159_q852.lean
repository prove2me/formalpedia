-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece159_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:55.28528+00:00
-- url     : https://prove2.me/submissions/ab9357a1-6a95-4b74-a65a-441afda86f4b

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
private theorem piece159_q852_oai : Chunk 3815264052 3815548904 :=
  certify 0x1c70f8c692274260c182e6811bd27a8f4b7058faa6c9032c413761a8945a509e3817710a793c8b48de8c10151b1f2814f5615d5e8773db2060208b8596e6da11bef9250a6a67e5ddf2237dab6981ac892bfa4e84b4dbe4812daeb5078b06d2f1eca606b224afe93a12d36d92fafec4636993ba68099a04d6e54353cafac33503cdd75f7834f4689ee68189c0d7e3d93acbd1b71bd4e73d6295d58a04489ae375eca2b4d06aa18e756a63ae08171fe76d9ca12f59415a6fe9cf7205c7f9db67284bd650569bfa73dc8171fe76d9c816707eeb61cd8719839b9a02e3cd90096931ed5afe4c32b865ebfae44a0c2b7c50171e6c804b4949a847925c3367303af0b61f8adb9202355bb41b9ee811f111409995e95790e8e05e7e05e8c89a453a384999e9e7a05bf4acc94e2161f43d98df06f6a8484b21021af1896dc84354026f58fb9d38ad31c7d6a87bde7d5a963fa9d68d1cc16f8fed6cd0a1c126e1d4a1212c84086bc625b7210d5004f645aa51181d96f6dedf3e195d9759a8b1e52243c724beba9a2429845312462fdc9d0898cd02f98d06086f957636dedf3e195d9759a8b1f53d13d4f8d9b198d1f22671140eb795eb414c30331dcbe980535966333f968a059633dfa387b281ff942db70a671140eb795eb414c3018d27a4e9514b8ab935a5d13dc947d5dd66d9a48fe8fe5ba541cbe604f35a8f023e3523aa417478ebb540b1dfcaacf4daec5cc70c9de248a169cde54f855aa7b5715575dbb95b87c720800167ffff797a2900677e93a8e9696060c0fb14983553681cacb01db94979c2e2761a31bea7818e4ea78717583c9293f2c054f38035f652fa02e7d9601a6b6940524911c95040af4ca8013cf8231fd2a480408d8165ee1b511786c901b47a11ed3fb60bbdf992038e67d29efb97e31d040c51584996b70d3086b8e04d7a1661e69b828353524082a10fc9af904e2caac96062ee335eacd22a58a57240415e9daeecfcded904a4810bf208bab49add1288f2c05b94031d982e2cd73e8e05a50e619b77697c732f240c1a9ce84f3569e1a4a8e0264da21e37e88986f4302ab39a1a691ceb055f81ade1032bfbc9b6221d1c09805824dfd48cf575ca480bf348f44f1955b42451c036ec48576550d561da2806f518645ae75649150c0b4483368bab5e227ed8e02e7e365347578913b020eee7219b35052cb4e9204dcc01f9d74b15e20ac70223de005570c288432a3810778329c90f80724a31c0545f0124f833037e28600d047f8d4464eaccf4028d17c45c49ae5cce080f3c3d8f371c71cd4051c0a0c69123bceb28742e2810a788eaee268cae7f450277629524e483cbcd28a025a5b60b12124698ac300fd4e894c73539179f813e5c29c31debf146fc06cbc4a7d82820b9c81a7788b6cb85b62befc058366e9f397f58b7603a1e10dff628cb289430197dfdc2729509969f8187b61114a9cd9ab6786cd01f3fb29719f102a69e180eaab7326ba9c0cc6672cd0279d27a47508dfb0f820403ef9e1e4cfef596fa14f02abb628a6548c6565ced9a03e3ddb5f77a20f3f8ad53403fc2e28f542b5cfa7e01b2e0b4bf3cb5146d454b036cd50c945b83ddbdf80eb06d5c98fb5b63b41002eb20ab7773f997eba9204a2b5cd0cc7552273f01d437f721fcabb4907c9202c8d8f31d60811edbf01d1e7bc9b18a0ebff542581060d13b01ed27a85db4900ececaf28a21ebbf12e381dfe4ea73c1be1a2ec09d9f98684f7f8dfc7ea48094b7fa357fe2e0d1b94901688f9a9e290affa7a040a6e108227fe04a0172407d8c973daa2cdb9d7e037b9f9f85ef1f83e5bd2400cbc50593527419c8119b98bacbb014c319bc901dd5b523f444165e7a0274dd71a54179cdc4bc70355059e4c5e0bc8236a3804cd2fc31009d74dc0801838007d7fffd7fffa800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3815264052) (instOfNatNat (nat_lit 3815264052))) (@OfNat.ofNat Nat (nat_lit 3815548904) (instOfNatNat (nat_lit 3815548904))) (@OfNat.ofNat Nat (nat_lit 417812597389691208692829865172643225016661722663936248109222124988224604668554098219989731486523886933944705645666579066364390258572133054751945203037782605188959432752563459609569843873562502202346123876537322209088289738916431840646710455593589658820826541452419997584804456890941393081037094656645306133565588704191862941126507790084249340355449536949756845267721783437076450853500244033784189905937514809112400353387131444299163597000111179998747850291678033454990231897478365478150983706445358361029060763025044628765918238243171263220184341666641867822130884972971918131370618818228725745030048015933938763242220809144789418869390411794844616562428734230073507406187892936970893735536771430532753718739587798095132605376855890310588577073498653637184469767289984583015607827443871719631478139314127579198347195677403268536011673103793919249288879289747094919613880615122345469594503882631002115052797106497830943408581756164085101833462071736167126500633238926932897144108015782425457537920888707475093298025286173258453574841001749291129713221949812114060161630243475285337651995820207433521608348199370230550632272065963205290057598849947437679976368054681084065642752078948456209559784054749220241950416443003739220771216312344276397837352637960038600838712631196363398820165552094224627732593574795597288889434420384600967898829493691859231463701502845654850827331296352014599111283040742416759860405283899080089036637599600617766323024030111075243248807111086579462319441027524255353378640160244701548014136487091036475980883544210927591290016785416512309531870661403230775952120020990085771331485797596892137260331943415229211691611758951106451921670400423656182461257954519347462571139645729931566705535420311113133087289131543394456035567423382974473022319597222392782167676798714298390209293005314191590093958475565789813005043160686131842504050758483172762888786528425034579522702823671567321795609737585704552557343977806332514316150414890309414589811957843887306402385628183804345787490741306974441827609473524358715968504565208915912870193389152551016408144505813622878736189342854844335167668524518560932588395479414003884953667042083283266534231628017406923680601850912492358820128872248864451491891982352304875279503284826926625956682159717070993326773016268997737742593500598276349541871830029382463409814265885356415047951918848725334919743815736483537977739579810288469205512331835044260507389424678427107711927669599794794951465883188560514373537454354713472245448208097303974277443341012255353001701999046059336385424990570998237873595619728923414004101157204732725479771489108404057602004930964317092481854678546051125406026638700490662263289763895365329634432437862231881940333091864325804323606726406728884211676222874544509879757230431731543983695678652661202332023047007299834379509570965121614004245394912172595521108698479361767817579990125606328997209306787270953060589147765933658770020557376475441306244275093608166490994682277485708357042672458993737925093087516708342514412424651994097850281144726978046740032898770768755632331335793600108850078731038833770122618409607101649039918224985249079172886456878826841196721885444234239232936976689998614122758568572347736805037083022422791368387985595242674991670273172886043187549166944862517366743501267826092638004014515981009702139461632) (instOfNatNat (nat_lit 417812597389691208692829865172643225016661722663936248109222124988224604668554098219989731486523886933944705645666579066364390258572133054751945203037782605188959432752563459609569843873562502202346123876537322209088289738916431840646710455593589658820826541452419997584804456890941393081037094656645306133565588704191862941126507790084249340355449536949756845267721783437076450853500244033784189905937514809112400353387131444299163597000111179998747850291678033454990231897478365478150983706445358361029060763025044628765918238243171263220184341666641867822130884972971918131370618818228725745030048015933938763242220809144789418869390411794844616562428734230073507406187892936970893735536771430532753718739587798095132605376855890310588577073498653637184469767289984583015607827443871719631478139314127579198347195677403268536011673103793919249288879289747094919613880615122345469594503882631002115052797106497830943408581756164085101833462071736167126500633238926932897144108015782425457537920888707475093298025286173258453574841001749291129713221949812114060161630243475285337651995820207433521608348199370230550632272065963205290057598849947437679976368054681084065642752078948456209559784054749220241950416443003739220771216312344276397837352637960038600838712631196363398820165552094224627732593574795597288889434420384600967898829493691859231463701502845654850827331296352014599111283040742416759860405283899080089036637599600617766323024030111075243248807111086579462319441027524255353378640160244701548014136487091036475980883544210927591290016785416512309531870661403230775952120020990085771331485797596892137260331943415229211691611758951106451921670400423656182461257954519347462571139645729931566705535420311113133087289131543394456035567423382974473022319597222392782167676798714298390209293005314191590093958475565789813005043160686131842504050758483172762888786528425034579522702823671567321795609737585704552557343977806332514316150414890309414589811957843887306402385628183804345787490741306974441827609473524358715968504565208915912870193389152551016408144505813622878736189342854844335167668524518560932588395479414003884953667042083283266534231628017406923680601850912492358820128872248864451491891982352304875279503284826926625956682159717070993326773016268997737742593500598276349541871830029382463409814265885356415047951918848725334919743815736483537977739579810288469205512331835044260507389424678427107711927669599794794951465883188560514373537454354713472245448208097303974277443341012255353001701999046059336385424990570998237873595619728923414004101157204732725479771489108404057602004930964317092481854678546051125406026638700490662263289763895365329634432437862231881940333091864325804323606726406728884211676222874544509879757230431731543983695678652661202332023047007299834379509570965121614004245394912172595521108698479361767817579990125606328997209306787270953060589147765933658770020557376475441306244275093608166490994682277485708357042672458993737925093087516708342514412424651994097850281144726978046740032898770768755632331335793600108850078731038833770122618409607101649039918224985249079172886456878826841196721885444234239232936976689998614122758568572347736805037083022422791368387985595242674991670273172886043187549166944862517366743501267826092638004014515981009702139461632)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece159_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece159_q852_oai
