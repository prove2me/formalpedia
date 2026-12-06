-- Prove2me | Definitions.hex_80.hex_23.Def_RNotes_PartI_Chapter05_ClassInvariant47Algebra
-- name    : RNotes_PartI_Chapter05_ClassInvariant47Algebra
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:16:31.705853+00:00
-- url     : https://prove2.me/theorems/802350a1-a672-5cd7-9b5f-e91ef4c743c3
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.ClassInvariant47Algebra
-- statement:
--   Support module `RNotes.PartI.Chapter05.ClassInvariant47Algebra` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 22 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.ClassInvariant47Algebra of the rnote repository at 70aab5fc.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Exact polynomial certificate for the discriminant -47 eta cycle.
All integer polynomial reductions below are explicit ring identities.
No determinant nonvanishing or numerical approximation is assumed.
-/
namespace RNotes.PartI.Chapter05.ClassInvariant47Algebra

open Complex
open scoped ComplexConjugate

noncomputable section

private def lcA (s a : ℂ) : ℂ := 262144*(256*s^3-a^3)
private def lcB (s a k : ℂ) : ℂ := -16*k*a*(k*s+512*a)*s
private def lcC (a ap k : ℂ) : ℂ := 16*(-262144*a^3+k^2*ap^2)

private def det47 (s a k : ℂ) : ℂ :=
  lcA s a*lcA s (-s^2-a)-lcB s a k*lcB s (-s^2-a) (-3518-k)

private def num47 (s a k : ℂ) : ℂ :=
  lcC a (-s^2-a) k*lcA s (-s^2-a)-
    lcB s a k*lcC (-s^2-a) a (-3518-k)

private def detRed (s a k : ℂ) : ℂ :=
  281474976710656*s^3
  - 72057594037927936*s^4
  + 30944655252127744*s^4*a
  + 17592186044416*s^4*a*k
  - 72057594037927936*s^5
  + 3659174697238528*s^6
  + 8796093022208*s^6*k
  + 17592186044416*s^9

private def numRed (s a k : ℂ) : ℂ :=
  -4503599627370496*s^2*a
  - 3777423736832*s^2*a*k
  - 490610884406673408*s^3
  - 140737488355328*s^3*k
  - 72057594037927936*s^3*a
  + 8796093022208*s^3*a*k
  - 13510798882111488*s^4
  - 11332271210496*s^4*k
  - 57385710876884992*s^4*a
  - 17592186044416*s^4*a*k
  + 72057594037927936*s^5
  + 8796093022208*s^5*k
  + 844424930131968*s^5*a
  + 708266950656*s^5*a*k
  + 26441055624757248*s^6
  + 8796093022208*s^6*k
  + 4503599627370496*s^6*a
  + 1125899906842624*s^7
  + 944355934208*s^7*k
  + 1652565976547328*s^7*a
  + 549755813888*s^7*a*k
  - 17592186044416*s^8*a
  - 14755561472*s^8*a*k
  - 17592186044416*s^10
  - 14755561472*s^10*k

private def C0 {R : Type*} [CommRing R] (s : R) : R :=
  2527394947684892672*s
  + 582885526931559677952*s^2
  + 1960505526130789318656*s^3
  + 4471625690563841949696*s^4
  + 2908464235299855138816*s^5
  + 700066888292910497792*s^6
  + 57722410765803905024*s^7
  - 50116779687702167552*s^8
  - 22077966798173503488*s^9
  - 6177162938684169472*s^10
  - 353153553103060992*s^11
  + 165794636277743616*s^12
  + 53074936181436256*s^13
  + 2664395846975488*s^14
  + 16725693169664*s^15
  - 1205155824511*s^16
  - 2199023255552*s^17

private def C1 {R : Type*} [CommRing R] (s : R) : R :=
  -9007199254740992
  - 11026452152993185792*s
  - 284734470601402155008*s^2
  - 740288615118297628672*s^3
  + 42094824427708481536*s^4
  + 86509805887431819264*s^5
  + 64057748941076168704*s^6
  + 15237716781008158720*s^7
  + 4268752075849372928*s^8
  + 134634747516157952*s^9
  - 157929314711502848*s^10
  - 52727851303977088*s^11
  - 2594027102797824*s^12
  + 16725693169664*s^13
  - 1205155824511*s^14
  + 2199023255552*s^15

private def C2 {R : Type*} [CommRing R] (s : R) : R :=
  3677561785679872*s
  + 840316037999099904*s^2
  - 6689496019756908544*s^3
  - 2189740150140370944*s^4
  + 223081052862676992*s^5
  + 402415251401736192*s^6
  + 162124785129676800*s^7
  + 22951708028043264*s^8
  - 7064766740692992*s^9
  - 3817892167400704*s^10
  - 753892251926528*s^11
  + 30540455477248*s^12
  + 35464947786592*s^13
  + 6455335845888*s^14
  - 29511122944*s^15
  - 1753598111*s^16

private def C3 {R : Type*} [CommRing R] (s : R) : R :=
  8644566576005120*s
  + 175329649229103104*s^2
  - 405286203500265472*s^3
  - 337611049672900608*s^4
  - 159607688177205248*s^5
  - 20895883612651520*s^6
  + 2874398004477952*s^7
  + 2943792169284864*s^8
  + 797656093818880*s^9
  + 29596099543040*s^10
  - 34959911530624*s^11
  - 6455335845888*s^12
  - 29511122944*s^13
  - 1753598111*s^14

private def P47 {R : Type*} [CommRing R] (s : R) : R :=
  -1
  + 82*s
  - s^2
  + 36*s^3
  + 8*s^4
  + s^5

private def Q47 {R : Type*} [CommRing R] (s : R) : R :=
  308519891074816
  + 107948550434304*s
  - 20823833706882982656*s^2
  - 451749793088241470353*s^3
  - 74912234085865501042*s^4
  + 92529483864705063437*s^5
  + 77311789986344197447*s^6
  + 42712732093102850337*s^7
  + 15873784381003644158*s^8
  + 4808597337135924379*s^9
  + 96306474366335585*s^10
  - 431140816176685426*s^11
  - 223799233010557448*s^12
  - 51548720326790692*s^13
  - 5013424087477989*s^14
  + 2199110031105659*s^15
  + 910858211341576*s^16
  + 147902620909945*s^17
  - 5471088658246*s^18
  - 4800183486674*s^19
  - 707442485375*s^20
  - 12025263332*s^21
  + 2014987768*s^22
  + 152926017*s^23
  - 1769472*s^24
  + 524288*s^25
  - 65536*s^26

set_option maxHeartbeats 12000000 in
private lemma det_reduce (s a k : ℂ) (ha : a^2+s^2*a+16*s=0)
    (hk : k^2+3518*k+4194304=0) : det47 s a k=detRed s a k := by
  unfold det47 lcA lcB detRed
  linear_combination (-68719476736*a^4
    + 1099511627776*s*a^2
    - 17592186044416*s^2
    + 236088983552*s^2*a^2*k
    + 67108864*s^2*a^2*k^2
    - 137438953472*s^2*a^3
    - 3777423736832*s^3*k
    - 1073741824*s^3*k^2
    + 1099511627776*s^3*a
    + 1622189539328*s^3*a*k
    + 1383333888*s^3*a*k^2
    + 262144*s^3*a*k^3
    + 3168338944*s^4*k^2
    + 1801216*s^4*k^3
    + 256*s^4*k^4
    + 236088983552*s^4*a*k
    + 67108864*s^4*a*k^2
    - 68719476736*s^4*a^2
    + 52776558133248*s^5
    + 461111296*s^5*k^2
    + 131072*s^5*k^3)*ha+(17179869184*s^4
    - 7377780736*s^4*a
    - 4194304*s^4*a*k
    + 17179869184*s^5
    - 14409728*s^5*k
    - 4096*s^5*k^2
    - 2097152*s^6*k)*hk

set_option maxHeartbeats 12000000 in
private lemma num_reduce (s a k : ℂ) (ha : a^2+s^2*a+16*s=0)
    (hk : k^2+3518*k+4194304=0) : num47 s a k=numRed s a k := by
  unfold num47 lcA lcB lcC numRed
  linear_combination (4194304*a^3*k^2
    - 1099511627776*a^4
    - 67108864*s*a*k^2
    + 17592186044416*s*a^2
    + 1622189539328*s*a^2*k
    + 922222592*s*a^2*k^2
    + 131072*s*a^2*k^3
    + 34359738368*s*a^3*k
    - 281474976710656*s^2
    - 25955032629248*s^2*k
    - 14755561472*s^2*k^2
    - 2097152*s^2*k^3
    - 549755813888*s^2*a*k
    + 3168338944*s^2*a*k^2
    + 1801216*s^2*a*k^3
    + 256*s^2*a*k^4
    + 83886080*s^2*a^2*k^2
    - 2199023255552*s^2*a^3
    - 201326592*s^3*k^2
    - 263882790666240*s^3*a
    - 1622189539328*s^3*a*k
    - 922222592*s^3*a*k^2
    - 131072*s^3*a*k^3
    + 68719476736*s^3*a^2*k
    - 549755813888*s^4*k
    - 3168338944*s^4*k^2
    - 1801216*s^4*k^3
    - 256*s^4*k^4
    + 159383552*s^4*a*k^2
    - 1099511627776*s^4*a^2
    + 281474976710656*s^5
    + 1622189539328*s^5*k
    + 922222592*s^5*k^2
    + 131072*s^5*k^3
    + 34359738368*s^5*a*k
    + 83886080*s^6*k^2)*ha+(1073741824*s^2*a
    + 118044491776*s^3
    + 33554432*s^3*k
    + 17179869184*s^3*a
    - 14409728*s^3*a*k
    - 4096*s^3*a*k^2
    + 3221225472*s^4
    + 14755561472*s^4*a
    + 4194304*s^4*a*k
    - 17179869184*s^5
    + 14409728*s^5*k
    + 4096*s^5*k^2
    - 201326592*s^5*a
    - 7377780736*s^6
    - 2097152*s^6*k
    - 1073741824*s^6*a
    + 900608*s^6*a*k
    + 256*s^6*a*k^2
    - 268435456*s^7
    - 461111296*s^7*a
    - 131072*s^7*a*k
    + 4194304*s^8*a
    + 4194304*s^10)*hk

set_option maxHeartbeats 16000000 in
private lemma centered_reduce (s a k : ℂ) (ha : a^2+s^2*a+16*s=0)
    (hk : k^2+3518*k+4194304=0) :
    2*(s^3*((numRed s a k)^2+16*numRed s a k*detRed s a k)+a^3*(detRed s a k)^2)=
      140737488355328*s^7*(C0 s+C1 s*(2*a+s^2)+C2 s*(k+1759)+
        C3 s*(2*a+s^2)*(k+1759)) := by
  unfold numRed detRed C0 C1 C2 C3
  linear_combination (158456325028528675187087900672*s^6*a
    + 40564819207303340847894502572032*s^7
    + 68048016534468246985861234688*s^7*k
    + 28537860175163661586792448*s^7*k^2
    - 81129638414606681695789005144064*s^7*a
    + 34840584465647742456760952160256*s^7*a^2
    + 19807040628566084398385987584*s^7*a^2*k
    + 740466406858314499149261759840256*s^8
    + 613399289465905926212516052992*s^8*k
    - 132906282293883294894260224*s^8*k^2
    + 10303464078655048575365203653296128*s^8*a
    - 8919189623205822068930803753025536*s^8*a^2
    - 5070602400912917605986812821504*s^8*a^2*k
    + 1915143377346074343170078589059072*s^8*a^3
    + 2177536529102983903547559510016*s^8*a^3*k
    + 618970019642690137449562112*s^8*a^3*k^2
    + 149746931579660625084104801299464192*s^9
    + 73502514840557064604562462081024*s^9*k
    - 1705945447203693594157252608*s^9*k^2
    - 9903827323412784973501168774807552*s^9*a
    - 34850487985962025498960145154048*s^9*a*k
    - 9903520314283042199192993792*s^9*a*k^2
    - 8919189623205822068930803753025536*s^9*a^2
    - 5070602400912917605986812821504*s^9*a^2*k
    + 77575146131566726453992249356189696*s^10
    + 52300969514353313247091383861248*s^10*k
    + 4322088439933144589051887616*s^10*k^2
    + 18249098040885590463946539344592896*s^10*a
    + 2535301200456458802993406410752*s^10*a*k
    - 1462215779292653691232186210975744*s^10*a^2
    - 831276736380132854594761916416*s^10*a^2*k
    - 17263992399343777685632262453854208*s^11
    + 2221019172982882885703391248384*s^11*k
    + 643889947572793255242235904*s^11*k^2
    + 7864504323815935206885546686152704*s^11*a
    + 2535301200456458802993406410752*s^11*a*k
    - 18934599909999634078890279988887552*s^12
    - 1457001468479459314990057521152*s^12*k
    + 340572348378075943166541824*s^12*k^2
    + 1489014705263103603423202452176896*s^12*a
    + 960022500465812403184270835712*s^12*a*k
    + 154742504910672534362390528*s^12*a*k^2
    - 4913255270159588631526034536136704*s^13
    - 414300540654935388286921736192*s^13*k
    + 20569049293235630379106304*s^13*k^2
    - 5070602400912917605986812821504*s^13*a
    + 2177536529102983903547559510016*s^13*a^2
    + 1237940039285380274899124224*s^13*a^2*k
    - 246488871844695547968248784879616*s^14
    + 268778059623281275154074697728*s^14*k
    + 115537713517793919151112192*s^14*k^2
    - 5070602400912917605986812821504*s^14*a
    + 37835161420679077341741933658112*s^15
    - 13351189628052080895763415040*s^15*k
    - 5710816817315297827487744*s^15*k^2
    - 1920045000931624806368541671424*s^15*a
    - 618970019642690137449562112*s^15*a*k
    + 34781163343762044203565794197504*s^16
    + 9803840602562629728022298624*s^16*k
    - 41803506115962394902528*s^16*k^2
    + 7065080964558215130642013749248*s^17
    + 3987188468816498846827806720*s^17*k
    + 604462909807314587353088*s^17*k^2
    - 116288992440370409573336481792*s^18
    - 136223781641587368075984896*s^18*k
    - 32447822825655101292544*s^18*k^2
    + 618970019642690137449562112*s^18*a
    + 618970019642690137449562112*s^19
    + 1038330330420963241361408*s^19*k
    + 435453188707941613568*s^19*k^2
    - 618970019642690137449562112*s^20)*ha+(-456605762802618585388679168*s^8
    + 2126500516702132718308163584*s^8*a
    + 41740581773834301515080138752*s^9
    - 4809070856265702791662534656*s^9*a
    + 33674628705365495661440532480*s^10
    + 88732963981665729908054163456*s^10*a
    - 73848334454495361570145566720*s^11
    - 5161508786844659261408018432*s^11*a
    - 55266799422320031864927027200*s^12
    + 2749692763173151041539538944*s^12*a
    - 9414509820248924698024345600*s^13
    - 3990078557104015069698588672*s^13*a
    + 2413453509437590040077139968*s^14
    + 332265705734708237235650560*s^14*a
    + 815245737770201201466408960*s^15
    + 2340996342493894114541568*s^15*a
    + 398718846881649884682780672*s^16
    + 57509274176291718765215744*s^16*a
    + 3121328456658525486055424*s^17
    - 4153321321683852965445632*s^17*a
    - 10190571722127515018330112*s^18
    - 55738008154616526536704*s^18*a
    - 4153321321683852965445632*s^19
    - 604462909807314587353088*s^19*a
    - 62705259173943592353792*s^20
    + 435453188707941613568*s^21*a
    + 435453188707941613568*s^23)*hk

private lemma lin_scaled (s a ap k U V : ℂ) (hs : s≠0)
    (han : a*ap=16*s)
    (hu : s^3*(U^2+16*U)+a^3=0)
    (hv : s^3*(V^2+16*V)+ap^3=0)
    (hc : 262144*s^3*U^3= -k^2*a*s^2*V^2+8192*k*a^2*s*V) :
    lcA s a*U+lcB s a k*V=lcC a ap k := by
  apply mul_left_cancel₀ hs
  unfold lcA lcB lcC
  linear_combination s*hc-262144*s*(U-16)*hu-k^2*a*hv+k^2*ap^2*han

private lemma centered (s a ap k kp U V : ℂ) (hs : s≠0)
    (hatr : a+ap= -s^2) (han : a*ap=16*s)
    (hktr : k+kp= -3518) (hkn : k*kp=4194304)
    (hu : s^3*(U^2+16*U)+a^3=0)
    (hv : s^3*(V^2+16*V)+ap^3=0)
    (hc : 262144*s^3*U^3= -k^2*a*s^2*V^2+8192*k*a^2*s*V)
    (hc' : 262144*s^3*V^3= -kp^2*ap*s^2*U^2+8192*kp*ap^2*s*U) :
    C0 s+C1 s*(2*a+s^2)+C2 s*(k+1759)+C3 s*(2*a+s^2)*(k+1759)=0 := by
  have ha' : ap= -s^2-a := by linear_combination hatr
  have hk' : kp= -3518-k := by linear_combination hktr
  have ha2 : a^2+s^2*a+16*s=0 := by linear_combination a*hatr-han
  have hk2 : k^2+3518*k+4194304=0 := by linear_combination k*hktr-hkn
  have hlin := lin_scaled s a ap k U V hs han hu hv hc
  have han' : ap*a=16*s := by rw [mul_comm,han]
  have hlin' := lin_scaled s ap a kp V U hs han' hv hu hc'
  rw [ha'] at hlin
  rw [ha',hk'] at hlin'
  have hdetN : det47 s a k*U=num47 s a k := by
    unfold det47 num47
    linear_combination (lcA s (-s^2-a))*hlin-(lcB s a k)*hlin'
  have hP : s^3*((num47 s a k)^2+16*num47 s a k*det47 s a k)+
      a^3*(det47 s a k)^2=0 := by
    calc
      _=(det47 s a k)^2*(s^3*(U^2+16*U)+a^3) := by rw [← hdetN]; ring
      _=0 := by rw [hu,mul_zero]
  rw [det_reduce s a k ha2 hk2,num_reduce s a k ha2 hk2] at hP
  have he := centered_reduce s a k ha2 hk2
  rw [hP,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 7 hs))

set_option maxHeartbeats 12000000 in
private lemma factor47 (s : ℂ) :
    C1 s*C0 s+1100223*C3 s*C2 s=73786976294838206464*s*P47 s*Q47 s := by
  unfold C0 C1 C2 C3 P47 Q47
  ring

set_option maxHeartbeats 12000000 in
/-- All of the positive high-degree terms in Q47 are bounded by a
constant times s². The negative quadratic coefficient dominates. -/
private lemma Q_neg (s : ℝ) (hlo : 1/256 < s) (hhi : s < 1/16) : Q47 s < 0 := by
  have hs0 : 0 < s := by linarith
  have hp2 : 0 < s^2 := pow_pos hs0 _
  have hlo2 : 1 ≤ 65536*s^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/256) hlo.le 2
    linarith only [h]
  have hlo1 : s ≤ 256*s^2 := by
    have h := mul_nonneg hs0.le (sub_nonneg.mpr hlo.le)
    nlinarith only [h]
  have hb (n : ℕ) : s^(n+2) ≤ (1/16:ℝ)^n*s^2 := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0.le hhi.le n) (sq_nonneg s)
  have hb5 : s^5 ≤ (1/16:ℝ)^3*s^2 := hb 3
  have hb6 : s^6 ≤ (1/16:ℝ)^4*s^2 := hb 4
  have hb7 : s^7 ≤ (1/16:ℝ)^5*s^2 := hb 5
  have hb8 : s^8 ≤ (1/16:ℝ)^6*s^2 := hb 6
  have hb9 : s^9 ≤ (1/16:ℝ)^7*s^2 := hb 7
  have hb10 : s^10 ≤ (1/16:ℝ)^8*s^2 := hb 8
  have hb15 : s^15 ≤ (1/16:ℝ)^13*s^2 := hb 13
  have hb16 : s^16 ≤ (1/16:ℝ)^14*s^2 := hb 14
  have hb17 : s^17 ≤ (1/16:ℝ)^15*s^2 := hb 15
  have hb22 : s^22 ≤ (1/16:ℝ)^20*s^2 := hb 20
  have hb23 : s^23 ≤ (1/16:ℝ)^21*s^2 := hb 21
  have hb25 : s^25 ≤ (1/16:ℝ)^23*s^2 := hb 23
  have hn3 : 0 ≤ s^3 := pow_nonneg hs0.le _
  have hn4 : 0 ≤ s^4 := pow_nonneg hs0.le _
  have hn11 : 0 ≤ s^11 := pow_nonneg hs0.le _
  have hn12 : 0 ≤ s^12 := pow_nonneg hs0.le _
  have hn13 : 0 ≤ s^13 := pow_nonneg hs0.le _
  have hn14 : 0 ≤ s^14 := pow_nonneg hs0.le _
  have hn18 : 0 ≤ s^18 := pow_nonneg hs0.le _
  have hn19 : 0 ≤ s^19 := pow_nonneg hs0.le _
  have hn20 : 0 ≤ s^20 := pow_nonneg hs0.le _
  have hn21 : 0 ≤ s^21 := pow_nonneg hs0.le _
  have hn24 : 0 ≤ s^24 := pow_nonneg hs0.le _
  have hn26 : 0 ≤ s^26 := pow_nonneg hs0.le _
  unfold Q47
  linarith only [hlo2, hlo1, hb5, hb6, hb7, hb8, hb9, hb10, hb15, hb16, hb17, hb22, hb23, hb25, hn3, hn4, hn11, hn12, hn13, hn14, hn18, hn19, hn20, hn21, hn24, hn26, hp2]

set_option maxHeartbeats 16000000 in
private lemma recover (x s : ℝ) (hx : 0<x) (hs : s=x^8) (hp : P47 s=0) :
    x^5+2*x^4+2*x^3+x^2-1=0 := by
  let u : ℝ := (8366
    + 9974*s
    + 6020*s^2
    + 1144*s^3
    + 121*s^4)/14725
  have hs0 : 0<s := by rw [hs]; positivity
  have hu0 : 0<u := by dsimp [u]; positivity
  have hu8 : u^8=s := by
    dsimp only [u]
    unfold P47 at hp
    linear_combination ((-23996222597645216290913491108096
      + 13697350872725587760683691743201*s
      + 54040316195726236376081802820370*s^2
      + 97557682999568703608685894117347*s^3
      + 160384008044884708113090537897288*s^4
      + 227962470114978677627692146969021*s^5
      + 263461149205654934045142674582943*s^6
      + 246670796819740624377951316004731*s^7
      + 190040709034025008847828492649598*s^8
      + 122510258867347612246970586769517*s^9
      + 66983057870956103361598032517485*s^10
      + 31374751437469963545066359311276*s^11
      + 12680011272265697052536896739434*s^12
      + 4443201859018819835137583726210*s^13
      + 1354036356275285539683698238015*s^14
      + 359393139828004282260581916001*s^15
      + 83087943880499586629817079479*s^16
      + 16708009161944733968453930515*s^17
      + 2913511713008606678040325693*s^18
      + 438392568043942220368749562*s^19
      + 56500035741064012739385084*s^20
      + 6170590126625458239116257*s^21
      + 562346970322557276343289*s^22
      + 41807943618653315279902*s^23
      + 2449289866586037874993*s^24
      + 106778058206935704380*s^25
      + 3107872638045244344*s^26
      + 45949729863572161*s^27)/(14725:ℝ)^8)*hp
  have huf : u^5+2*u^4+2*u^3+u^2-1=0 := by
    dsimp only [u]
    unfold P47 at hp
    linear_combination ((29647023628830328849
      + 57802296761017671098*s
      + 64579893647922326927*s^2
      + 51550747195706592120*s^3
      + 31659924632788603853*s^4
      + 15517868807872752707*s^5
      + 6164578800885737595*s^6
      + 1998524429051921078*s^7
      + 528234339608227692*s^8
      + 113218704502998655*s^9
      + 19457902999328893*s^10
      + 2634667542322662*s^11
      + 272824388870055*s^12
      + 20554444381328*s^13
      + 1018633402512*s^14
      + 25937424601*s^15)/(14725:ℝ)^5)*hp
  have he8 : x^8=u^8 := hs.symm.trans hu8.symm
  have hxu : x=u := by
    rcases lt_trichotomy x u with hlt|heq|hgt
    · exact False.elim ((ne_of_lt (pow_lt_pow_left₀ hlt hx.le (n:=8) (by decide))) he8)
    · exact heq
    · exact False.elim ((ne_of_gt (pow_lt_pow_left₀ hgt hu0.le (n:=8) (by decide))) he8)
  rw [hxu]
  exact huf

set_option maxHeartbeats 12000000 in
/-- Algebraic elimination on the two conjugate halves of the norm-32 cycle. -/
theorem finish (x s : ℝ) (a ap k kp U V : ℂ)
    (hx : 0<x) (hsx : s=x^8) (hlo : 1/256<s) (hhi : s<1/16)
    (hatr : a+ap= -((s:ℂ)^2)) (han : a*ap=16*(s:ℂ))
    (hktr : k+kp= -3518) (hkn : k*kp=4194304)
    (hu : (s:ℂ)^3*(U^2+16*U)+a^3=0)
    (hv : (s:ℂ)^3*(V^2+16*V)+ap^3=0)
    (hc : 262144*(s:ℂ)^3*U^3= -k^2*a*(s:ℂ)^2*V^2+8192*k*a^2*(s:ℂ)*V)
    (hc' : 262144*(s:ℂ)^3*V^3= -kp^2*ap*(s:ℂ)^2*U^2+8192*kp*ap^2*(s:ℂ)*U) :
    x^5+2*x^4+2*x^3+x^2-1=0 := by
  let S : ℂ := s
  have hs0 : 0<s := by linarith
  have hS0 : S≠0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have h := centered S a ap k kp U V hS0 hatr han hktr hkn hu hv hc hc'
  have h' := centered S ap a kp k V U hS0
    (by rw [add_comm]; exact hatr) (by rw [mul_comm]; exact han)
    (by rw [add_comm]; exact hktr) (by rw [mul_comm]; exact hkn) hv hu hc' hc
  have hap : 2*ap+S^2= -(2*a+S^2) := by linear_combination 2*hatr
  have hkp : kp+1759= -(k+1759) := by linear_combination hktr
  rw [hap,hkp] at h'
  let b := 2*a+S^2
  let j := k+1759
  change C0 S+C1 S*b+C2 S*j+C3 S*b*j=0 at h
  change C0 S+C1 S*(-b)+C2 S*(-j)+C3 S*(-b)*(-j)=0 at h'
  have h1 : C0 S+C3 S*b*j=0 := by linear_combination (h+h')/2
  have h2 : C1 S*b+C2 S*j=0 := by linear_combination (h-h')/2
  have hj2 : j^2= -1100223 := by
    dsimp only [j]
    linear_combination k*hktr-hkn
  have he : C1 S*C0 S+1100223*C3 S*C2 S=0 := by
    linear_combination C1 S*h1-C3 S*j*h2+C3 S*C2 S*hj2
  have hf := factor47 S
  rw [he] at hf
  have hz : (73786976294838206464*S)*(P47 S*Q47 S)=0 := by linear_combination -hf
  have hpq := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hS0)
  have hcQ : Q47 S=Complex.ofReal (Q47 (R:=ℝ) s) := by
    dsimp only [S]
    unfold Q47
    push_cast <;> ring
  have hQ0 : Q47 S≠0 := by
    rw [hcQ]
    exact Complex.ofReal_ne_zero.mpr (Q_neg s hlo hhi).ne
  have hpC := (mul_eq_zero.mp hpq).resolve_right hQ0
  have hcP : P47 S=Complex.ofReal (P47 (R:=ℝ) s) := by
    dsimp only [S]
    unfold P47
    push_cast <;> ring
  have hp : P47 s=0 := by
    have hh : Complex.ofReal (P47 (R:=ℝ) s) = (0:ℂ) := hcP.symm.trans hpC
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_zero] using hh
  exact recover x s hx hsx hp

end
end RNotes.PartI.Chapter05.ClassInvariant47Algebra


