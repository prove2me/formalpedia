-- Prove2me | solution 1 for Hlawka330.b0r33
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:09:51.981366+00:00
-- url     : https://prove2.me/submissions/7d3ff6cb-52ca-4a63-9d32-04f0fa334877

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative133d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111914586429, 10111914586432), (10224202940460, 10224202940463), (10336863420827, 10336863420830),
  (10449894405970, 10449894405973), (10563294293641, 10563294293644), (10677061500541, 10677061500544), (10791194461948, 10791194461951),
  (10905691631365, 10905691631368), (11020551480177, 11020551480180), (11135772497313, 11135772497316), (11251353188919, 11251353188922),
  (11367292078040, 11367292078043), (11483587704308, 11483587704311), (11600238623640, 11600238623643), (11717243407945, 11717243407948),
  (11834600644831, 11834600644834), (11952308937329, 11952308937332), (12070366903616, 12070366903619), (12188773176753, 12188773176756),
  (12307526404417, 12307526404420), (12426625248654, 12426625248657), (12546068385626, 12546068385629), (12665854505370, 12665854505373),
  (12785982311563, 12785982311566), (12906450521290, 12906450521293), (13027257864818, 13027257864821), (13148403085376, 13148403085379),
  (13269884938942, 13269884938945), (13391702194027, 13391702194030), (13513853631476, 13513853631479), (13636338044264, 13636338044267),
  (13759154237298, 13759154237301), (13882301027231, 13882301027234), (14005777242265, 14005777242268), (14129581721978, 14129581721981),
  (14253713317137, 14253713317140), (14378170889524, 14378170889527), (14502953311765, 14502953311768), (14628059467165, 14628059467168),
  (14753488249535, 14753488249538), (14879238563041, 14879238563044), (15005309322039, 15005309322042), (15131699450924, 15131699450927),
  (15258407883980, 15258407883983), (15385433565227, 15385433565230), (15512775448284, 15512775448287), (15640432496219, 15640432496222),
  (15768403681415, 15768403681418), (15896687985434, 15896687985437), (16025284398879, 16025284398882), (16154191921269, 16154191921272),
  (16283409560908, 16283409560911), (16412936334759, 16412936334762), (16542771268320, 16542771268323), (16672913395509, 16672913395512),
  (16803361758538, 16803361758541), (16934115407803, 16934115407806), (17065173401764, 17065173401767), (17196534806842, 17196534806845),
  (17328198697302, 17328198697305), (17460164155148, 17460164155151), (17592430270018, 17592430270021), (17724996139084, 17724996139087),
  (17857860866941, 17857860866944), (17991023565519, 17991023565522), (18124483353978, 18124483353981), (18258239358613, 18258239358616),
  (18392290712761, 18392290712764), (18526636556710, 18526636556713), (18661276037606, 18661276037609), (18796208309363, 18796208309366),
  (18931432532579, 18931432532582), (19066947874447, 19066947874450), (19202753508671, 19202753508674), (19338848615386, 19338848615389),
  (19475232381071, 19475232381074), (19611903998475, 19611903998478), (19748862666534, 19748862666537), (19886107590295, 19886107590298),
  (20023637980843, 20023637980846), (20161453055219, 20161453055222), (20299552036355, 20299552036358), (20437934152996, 20437934152999),
  (20576598639634, 20576598639637), (20715544736432, 20715544736435), (20854771689161, 20854771689164), (20994278749131, 20994278749134),
  (21134065173123, 21134065173126), (21274130223327, 21274130223330), (21414473167273, 21414473167276), (21555093277775, 21555093277778),
  (21695989832861, 21695989832864), (21837162115719, 21837162115722), (21978609414632, 21978609414635), (22120331022923, 22120331022926),
  (22262326238893, 22262326238896), (22404594365766, 22404594365769), (22547134711633, 22547134711636), (22689946589395, 22689946589398),
  (22833029316709, 22833029316712), (22976382215937, 22976382215940), (23120004614088, 23120004614091), (23263895842772, 23263895842775),
  (23408055238142, 23408055238145), (23552482140851, 23552482140854), (23697175895997, 23697175896000), (23842135853076, 23842135853079),
  (23987361365932, 23987361365935), (24132851792714, 24132851792717), (24278606495825, 24278606495828), (24424624841878, 24424624841881),
  (24570906201649, 24570906201652), (24717449950036, 24717449950039), (24864255466011, 24864255466014), (25011322132578, 25011322132581),
  (25158649336732, 25158649336735), (25306236469414, 25306236469417), (25454082925473, 25454082925476), (25602188103622, 25602188103625),
  (25750551406400, 25750551406403), (25899172240129, 25899172240132), (26048050014880, 26048050014883), (26197184144430, 26197184144433),
  (26346574046228, 26346574046231), (26496219141353, 26496219141356), (26646118854479, 26646118854482), (26796272613842, 26796272613845),
  (26946679851197, 26946679851200)
]

def supportGridRelative133d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative133d40n128[i.val]!⟩

theorem supportGridValidRelative133d40n128 : supportGridRelative133d40n128.Valid (133/93:ℚ) (133/93:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (53/16 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (581888969909/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1605186443587/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3081888969909/2500000000000 : ℝ) ^ (53/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3081888969909/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(53/16:ℚ)) ⟨3081888969909, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13932742323223/10000000000000 : ℝ) ^ (53/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13932742323223/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(53/16:ℚ)) ⟨13932742323223, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (53/16 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(70169279/58300000:ℚ),(258358449/116600000:ℚ),(22401/31250:ℚ),(581888969909/2500000000000:ℚ),(1605186443587/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0330_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(304783/25000000:ℚ),(304783/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0330_0_valid : cap_relativeHlawka330Band0Box0330_0.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0330_0) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0330_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(246203/100000000:ℚ),(304783/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0330_1_valid : cap_relativeHlawka330Band0Box0330_1.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0330_1) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0330_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9975676792069/10000000000000:ℚ),(109603/5000000:ℚ),(1218269/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0330_2_valid : cap_relativeHlawka330Band0Box0330_2.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0330_2) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0330_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9975676796137/10000000000000:ℚ),(109603/5000000:ℚ),(61507/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0330_3_valid : cap_relativeHlawka330Band0Box0330_3.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0330_3) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0330_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2487847542969/2500000000000:ℚ),(2190509/100000000:ℚ),(2190509/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0330_4_valid : cap_relativeHlawka330Band0Box0330_4.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0330_4) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0330 : ChartReplay 128 82 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative133d40n128 (by decide) (133/93:ℚ) 19813630746827843291306979168056227854680964033857377725653837051651008799736184979334889152100483228359700388976067971090151186315838162835301590056380702067320266231326998280367144389770723508168735509681303396762435148258014625950205504708794894868602355147775232733283887079073854575816074199494023150654882002112642288357241600451460757746461622933783113239748154490781362919257408362916819327681291118633083477346443317743482670632466429330727546232554182593564912826609747467482788353572126569142737984138782821115222010685563171738556364838490862345627910238651242766751415939823975414346828527404277113925966826345146307025905682639534040768901651070941048328292240446438560192009282703355179429893695168507740291382575639826723707957393242294135669881479338076516750561472939270020182110373771255431045475632770236687728519282533722162290375929073394944431469029840907826505301391435275915062329312491960238753418530506046108338338758222859479661703631693150983937592408526623722912981710919297048263706972276338052015376162579670267576527060642902894259853292431808682476466425973049035092571721954830430020949691185251060866301904152397131676530812514498059644226235231882685084819690967435552867644332648472761754510257498548757213619098432333498847487022433679203719283318475313348066162897173166111856774205068352476476200378486732954053115771204482657806276884843354084469025660785840182350649824497193925297410922202243754394649652160042663689536133620122466815222632929246145581325210858052360801883064203310075367100562278410767028632513790512170947280309271075272898514427068420866175128146689337408556748178724702038263506316814640452971799090156040873592321015276029453710138962146507603479634211389490850488298635941079893875205733659942366840563935104053182634154910730727884927366814277095180337627904647786577296507838852237306135818272985214250149238988675419685869295242394640919144863121047412649382908433865734417725180594994898906003269752533753962029655397558512361198101338101884375869173007463233093170544226389712126536343327025484048343280444004181376302544753431937558424430482683319621 j.val
  caps := ![cap_relativeHlawka330Band0Box0330_0,cap_relativeHlawka330Band0Box0330_1,cap_relativeHlawka330Band0Box0330_2,cap_relativeHlawka330Band0Box0330_3,cap_relativeHlawka330Band0Box0330_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0330_0 : ReplayLeaf 82 5 := (decodeReplayLeaf 16 3654896060892485271618545677588130466601593022893891660850509306181367375208200443429876483437242291721615213705141231792376799123616106324771841624635370535013637910796141321265076568909736568207818002321591900998065905907250505018335878304731392 (-6135476462932524831/1457500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0330_1 : ReplayLeaf 82 5 := (decodeReplayLeaf 16 3664567442794887117055140706645955926971956762690902805668875468039924106036970155339110594879625545739395412580800114813731153969904048499841947648315109048701533499958755114225705186563033389641330512018232410318047582542380595986870570863268096 (-1230342385946831682989889/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0330_2 : ReplayLeaf 82 5 := (decodeReplayLeaf 16 3663568204366416160499590478564446091857313389330351994534548082093387248543376195778704957851116508102476718442193262540723522202733019538857443317367715284964620424236721884591221389711668996982400242068438315575813090301751338943612362813005953 (-1230006896241754867544667/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0330_3 : ReplayLeaf 82 5 := (decodeReplayLeaf 16 3664553064888766546584101459840214538373034344689861850851665502731435652061939855790094506769323071980009520533810892076473726222474080457838906204874037640200648819148748778212907332152885018229974646646885983428293631850218836839208163662336258 (-1230337519638879239017833/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0330_4 : ReplayLeaf 82 5 := (decodeReplayLeaf 16 3664748833625006739072291507330021188708484495922218677236947511384173830264459990038862093152825233507823107156139979297756720961614130410986538100587795340381721909799257081074526276181591069073653180889753702598319324376848090601752452667842689 (-38450101809095903628519/9109375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0330_5 : ReplayLeaf 82 5 := (decodeReplayLeaf 16 3663629570936744271148366081068463219652203636742029236230734083625517737702092264329334485847871399512130373294511183049651834253309699368845801392631450738567745931749596788280897711707479053466232914876075189226568398132764201621061701412589697 (-1230027482076332862435003/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0330_6 : ReplayLeaf 82 5 := (decodeReplayLeaf 16 3665234843317596764710595781223315613356661507461359884297520108153263703065472540448362633798484572612932491091053401087758243112208421272876793342419147119206262764265461569880383354333493307736056413881821619132625309830518516973157687018885377 (-1230566452326683161531233/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0330_7 : ReplayLeaf 82 5 := (decodeReplayLeaf 16 3664991773353973267673802698212945084247146613283415942800174762428774189483390772692524305704913831185692291670880446476930731556592919006597715521360259464519943728777426919737044329073973177934001286573597368917238242812759245826682613731135746 (-1230484822485060941414997/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0330_8 : ReplayLeaf 82 5 := (decodeReplayLeaf 16 3663889883968940269580151717451196179778183174108992231960876324435461971618727340608244180025999776889680766311914767223839972245614972600668918873357555616488766701078601467526394292774633037722875950771527600377310937029370549113994020439429378 (-1230114886036503728235003/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0330_9 : ReplayLeaf 82 5 := (decodeReplayLeaf 16 3663654966694837797258154230797313991245295325796512226679292648766021098250370464394632359789739502751538186284743163801147079599609396305525111485135724816291247020280989027517878304775050575146715117768188371834521964176931597401732601723719938 (-1230036008530242267389889/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0330_10 : ReplayLeaf 82 5 := (decodeReplayLeaf 16 3663342716081473468195785425720693942004351908496449330077930999133039562521046857379627879226641956055653762917572069212541777929325179224816874279234174139314182401601911940845897459277545623150389513527406403856245944400552690956203340641571074 (-245986235607127112077791/58300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0330 : ChartTree 82 5 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0330_0)
      (.leaf leaf_relativeHlawka330Band0Box0330_1))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0330_2)
        (.leaf leaf_relativeHlawka330Band0Box0330_3))
      (.split 0 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0330_4)
            (.leaf leaf_relativeHlawka330Band0Box0330_5))
          (.leaf leaf_relativeHlawka330Band0Box0330_6))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0330_7)
            (.leaf leaf_relativeHlawka330Band0Box0330_8))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0330_9)
            (.leaf leaf_relativeHlawka330Band0Box0330_10)))))

private def supportIndex_relativeHlawka330Band0Box0330 {n : ℕ} (start : ℕ) (h : start+n≤82)
    (j : Fin n) : Fin 82 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0330_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0330.support (supportIndex_relativeHlawka330Band0Box0330 0 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0330_through82 : ∀ j : Fin 18, ((model_relativeHlawka330Band0Box0330.support (supportIndex_relativeHlawka330Band0Box0330 64 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0330 : ∀ j, ((model_relativeHlawka330Band0Box0330.support j).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0330 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0330_through64 a
    rwa [hEq] at hValid
  by_cases ht82 : j.val<82
  · let a : Fin 18 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0330 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0330_through82 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0330_0_valid : leaf_relativeHlawka330Band0Box0330_0.Valid model_relativeHlawka330Band0Box0330 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0330) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0330_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0330_1_valid : leaf_relativeHlawka330Band0Box0330_1.Valid model_relativeHlawka330Band0Box0330 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0330) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0330_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0330_2_valid : leaf_relativeHlawka330Band0Box0330_2.Valid model_relativeHlawka330Band0Box0330 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0330) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0330_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0330_3_valid : leaf_relativeHlawka330Band0Box0330_3.Valid model_relativeHlawka330Band0Box0330 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0330) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0330_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0330_4_valid : leaf_relativeHlawka330Band0Box0330_4.Valid model_relativeHlawka330Band0Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0330_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0330_5_valid : leaf_relativeHlawka330Band0Box0330_5.Valid model_relativeHlawka330Band0Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0330_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0330_6_valid : leaf_relativeHlawka330Band0Box0330_6.Valid model_relativeHlawka330Band0Box0330 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0330) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0330_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0330_7_valid : leaf_relativeHlawka330Band0Box0330_7.Valid model_relativeHlawka330Band0Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0330_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0330_8_valid : leaf_relativeHlawka330Band0Box0330_8.Valid model_relativeHlawka330Band0Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0330_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0330_9_valid : leaf_relativeHlawka330Band0Box0330_9.Valid model_relativeHlawka330Band0Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band0Box0330_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0330_10_valid : leaf_relativeHlawka330Band0Box0330_10.Valid model_relativeHlawka330Band0Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0330_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0330 : tree_relativeHlawka330Band0Box0330.Valid model_relativeHlawka330Band0Box0330 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band0Box0330_0_valid,leaf_relativeHlawka330Band0Box0330_1_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0330_2_valid,leaf_relativeHlawka330Band0Box0330_3_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0330_4_valid,leaf_relativeHlawka330Band0Box0330_5_valid⟩,leaf_relativeHlawka330Band0Box0330_6_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0330_7_valid,leaf_relativeHlawka330Band0Box0330_8_valid⟩,⟨leaf_relativeHlawka330Band0Box0330_9_valid,leaf_relativeHlawka330Band0Box0330_10_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0330 (p : ℝ) (hpa : (53/16 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0330.orders model_relativeHlawka330Band0Box0330.signs := by
    simpa only [model_relativeHlawka330Band0Box0330,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0330.orders model_relativeHlawka330Band0Box0330.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0330.orders model_relativeHlawka330Band0Box0330.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0330.caps j).Valid (53/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0330_0_valid
    · exact cap_relativeHlawka330Band0Box0330_1_valid
    · exact cap_relativeHlawka330Band0Box0330_2_valid
    · exact cap_relativeHlawka330Band0Box0330_3_valid
    · exact cap_relativeHlawka330Band0Box0330_4_valid
  have hExtra : model_relativeHlawka330Band0Box0330.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0330.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0330,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0330.signs i (model_relativeHlawka330Band0Box0330.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0330 p (53/16 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridRelative133d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative133d40n128,support_relativeHlawka330Band0Box0330,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0330 valid_relativeHlawka330Band0Box0330
private def cap_relativeHlawka330Band0Box0331_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(304783/25000000:ℚ),(246203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0331_0_valid : cap_relativeHlawka330Band0Box0331_0.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0331_0) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0331_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975676792069/10000000000000:ℚ),(1218269/100000000:ℚ),(109603/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0331_2_valid : cap_relativeHlawka330Band0Box0331_2.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0331_2) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0331 : ChartReplay 128 41 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative133d40n128 (by decide) (133/93:ℚ) 67347282823566878881593488604849689306916524833787279057814721822683358373864021962055935291882730497395784598991457199572852178575036890205609966293880461138476067761735912901052375035626527787423822114902361981552175788674863369581546383803554701573135818590709055335039581403695224526642065448768621138120159704523311440225702889650635444802443589153005334984405130703799547952118980467103945240545611129210649574240535299010920189866475537331713660842780544189546691225902158999503392901639757650313720956931244399981736072014656349945409916068618812835990091721298944691054243567959734865624102426448041443660821801934301243008633290439970742564901769889991569359666468199590893753459859342391761046266107134930722917723945694869613144758850276232135889258445727523121025527148502815582010019585706654745412283231497793584467013986797440340706767701084989638712705773282948328596892877011624054152950528397855854681419497535994822017474866583288341067701052188272115086336518353263288043501652963478229201927341624564034740544580537307412648664393921438344 j.val
  caps := ![cap_relativeHlawka330Band0Box0331_0,cap_relativeHlawka330Band0Box0330_1,cap_relativeHlawka330Band0Box0331_2,cap_relativeHlawka330Band0Box0330_0,cap_relativeHlawka330Band0Box0330_2,cap_relativeHlawka330Band0Box0330_3,cap_relativeHlawka330Band0Box0330_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0331_0 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3665234921458391465264819165847144337781230163038879309203560056024916250598190632559407938069008139062795201189867404637680705430864105712012234560074554141942090632238619147355492126219695156131911742895670869879042775615329862940448464954429696 (-615283232317094628372611/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0331_1 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3661272662257103814646381903063126897578492037343875535334286287952937269376421775606436327744259626449198618230248476607745364540760288479004322573200725508109404538742190852471870477505413723147496221649992185133093710802336501437329115444539522 (-614618078822859400228861/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0331_2 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3664218622289867486027685606941468205850609578232041750079633840388397879153290250666162417891441049921953251598397159171690803759408791624038259494016819512284370316885599546474459501539449295896170359203050415759652554702525542208171284996788483 (-1230225255006656915713219/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0331_3 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3663345685431650677803070885339015329132122780876106203825061952422298374827548946987170754334332288576608544668792889749744072565095300713264948793635348120858231688682058567677125108774707306451018124607054553751753655801956999604315980046766337 (-1229932176779570205347611/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0331_4 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3664680121820030815547617187445040230101306574389274779301971292024072147306258587026016224326171301133131258228200995500828030105924355158562146127043371354414504268511182845394106726067218240771026587339592836158955156896244192674685638284644609 (-1230380182077958653147611/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0331_5 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3663519809167915717506573683328264767911663800238658248655166566025502671815921716733810724325347358501042518363966078570741986885835526920593025787314414740350058497800225767783247087806535012431493439665895755895456446699756785861987353115340928 (-1229990616122260191289889/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0331_6 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3665189026765302456345750571705526982574072561557726302676304581273501689975510555800250030639754186739611019913116537827765167313076758753411059516533997210341732745225915990825668523601680959813748309500974972400508766059665261149334640756232449 (-98444085199856739639/23320000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0331_7 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3662585557833233749683238740721603084384620799104850596088574779680782308796431026491366733804776007419926514464784817382681635932969521682710016297371236682231797789079706863146150324138206764270879730929975922209453506120373860796921201775566976 (-1229676943088918979789889/291500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0331 : ChartTree 41 7 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0331_0)
        (.leaf leaf_relativeHlawka330Band0Box0331_1))
      (.leaf leaf_relativeHlawka330Band0Box0331_2))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0331_3)
          (.leaf leaf_relativeHlawka330Band0Box0331_4))
        (.leaf leaf_relativeHlawka330Band0Box0331_5))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0331_6)
        (.leaf leaf_relativeHlawka330Band0Box0331_7)))

private theorem support_relativeHlawka330Band0Box0331 : ∀ j, ((model_relativeHlawka330Band0Box0331.support j).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band0Box0331_0_valid : leaf_relativeHlawka330Band0Box0331_0.Valid model_relativeHlawka330Band0Box0331 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0331) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0331_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0331_1_valid : leaf_relativeHlawka330Band0Box0331_1.Valid model_relativeHlawka330Band0Box0331 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0331) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0331_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0331_2_valid : leaf_relativeHlawka330Band0Box0331_2.Valid model_relativeHlawka330Band0Box0331 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0331) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0331_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0331_3_valid : leaf_relativeHlawka330Band0Box0331_3.Valid model_relativeHlawka330Band0Box0331 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0331) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0331_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0331_4_valid : leaf_relativeHlawka330Band0Box0331_4.Valid model_relativeHlawka330Band0Box0331 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0331) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0331_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0331_5_valid : leaf_relativeHlawka330Band0Box0331_5.Valid model_relativeHlawka330Band0Box0331 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0331) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0331_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0331_6_valid : leaf_relativeHlawka330Band0Box0331_6.Valid model_relativeHlawka330Band0Box0331 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0331) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0331_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0331_7_valid : leaf_relativeHlawka330Band0Box0331_7.Valid model_relativeHlawka330Band0Box0331 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0331) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0331_7 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0331 : tree_relativeHlawka330Band0Box0331.Valid model_relativeHlawka330Band0Box0331 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band0Box0331_0_valid,leaf_relativeHlawka330Band0Box0331_1_valid⟩,leaf_relativeHlawka330Band0Box0331_2_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0331_3_valid,leaf_relativeHlawka330Band0Box0331_4_valid⟩,leaf_relativeHlawka330Band0Box0331_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0331_6_valid,leaf_relativeHlawka330Band0Box0331_7_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0331 (p : ℝ) (hpa : (53/16 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0331.orders model_relativeHlawka330Band0Box0331.signs := by
    simpa only [model_relativeHlawka330Band0Box0331,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0331.orders model_relativeHlawka330Band0Box0331.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0331.orders model_relativeHlawka330Band0Box0331.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0331.caps j).Valid (53/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0331_0_valid
    · exact cap_relativeHlawka330Band0Box0330_1_valid
    · exact cap_relativeHlawka330Band0Box0331_2_valid
    · exact cap_relativeHlawka330Band0Box0330_0_valid
    · exact cap_relativeHlawka330Band0Box0330_2_valid
    · exact cap_relativeHlawka330Band0Box0330_3_valid
    · exact cap_relativeHlawka330Band0Box0330_4_valid
  have hExtra : model_relativeHlawka330Band0Box0331.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0331.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0331,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0331.signs i (model_relativeHlawka330Band0Box0331.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0331 p (53/16 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridRelative133d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative133d40n128,support_relativeHlawka330Band0Box0331,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0331 valid_relativeHlawka330Band0Box0331
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (53/16 : ℝ)≤p) (hb : p≤(133/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0330 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0331 p ha hb X h he ht

#print axioms solution
