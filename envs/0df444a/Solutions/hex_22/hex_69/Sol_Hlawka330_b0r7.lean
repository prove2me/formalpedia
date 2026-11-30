-- Prove2me | solution 1 for Hlawka330.b0r7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:54:42.97408+00:00
-- url     : https://prove2.me/submissions/bdad9880-09e8-43de-b9fe-19f20a84add9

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

def gridExponentsRelative53d16n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224571486363, 10224571486366), (10450642030698, 10450642030701), (10678198698519, 10678198698522),
  (10907228858977, 10907228858980), (11137720173358, 11137720173361), (11369660584175, 11369660584178), (11603038304822, 11603038304825),
  (11837841809744, 11837841809747), (12074059825099, 12074059825102), (12311681319877, 12311681319880), (12550695497451, 12550695497454),
  (12791091787525, 12791091787528), (13032859838468, 13032859838471), (13275989510000, 13275989510003), (13520470866213, 13520470866216),
  (13766294168913, 13766294168916), (14013449871254, 14013449871257), (14261928611658, 14261928611661), (14511721207994, 14511721207997),
  (14762818652018, 14762818652021), (15015212104035, 15015212104038), (15268892887804, 15268892887807), (15523852485636, 15523852485639),
  (15780082533711, 15780082533714), (16037574817571, 16037574817574), (16296321267801, 16296321267804), (16556313955884, 16556313955887),
  (16817545090215, 16817545090218), (17080007012265, 17080007012268), (17343692192907, 17343692192910), (17608593228866, 17608593228869),
  (17874702839314, 17874702839317), (18142013862583, 18142013862586), (18410519253008, 18410519253011), (18680212077880, 18680212077883),
  (18951085514506, 18951085514509), (19223132847383, 19223132847386), (19496347465463, 19496347465466), (19770722859520, 19770722859523),
  (20046252619609, 20046252619612), (20322930432601, 20322930432604), (20600750079821, 20600750079824), (20879705434747, 20879705434750),
  (21159790460800, 21159790460803), (21440999209197, 21440999209200), (21723325816882, 21723325816885), (22006764504516, 22006764504519),
  (22291309574545, 22291309574548), (22576955409311, 22576955409314), (22863696469243, 22863696469246), (23151527291088, 23151527291091),
  (23440442486204, 23440442486207), (23730436738912, 23730436738915), (24021504804884, 24021504804887), (24313641509590, 24313641509593),
  (24606841746792, 24606841746795), (24901100477077, 24901100477080), (25196412726437, 25196412726440), (25492773584892, 25492773584895),
  (25790178205146, 25790178205149), (26088621801294, 26088621801297), (26388099647552, 26388099647555), (26688607077034, 26688607077037),
  (26990139480557, 26990139480560)
]

def supportGridRelative53d16n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative53d16n64[i.val]!⟩

theorem supportGridValidRelative53d16n64 : supportGridRelative53d16n64.Valid (53/37:ℚ) (53/37:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0070_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0070_0_valid : cap_relativeHlawka330Band0Box0070_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0070_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0070_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(126821/50000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0070_1_valid : cap_relativeHlawka330Band0Box0070_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0070_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0070_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(2236501/100000000:ℚ),(155521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0070_2_valid : cap_relativeHlawka330Band0Box0070_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0070_2) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0070_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0070_3_valid : cap_relativeHlawka330Band0Box0070_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0070_3) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0070_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975233367139/5000000000000:ℚ),(1746/78125:ℚ),(1746/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0070_4_valid : cap_relativeHlawka330Band0Box0070_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0070_4) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0070 : ChartReplay 64 70 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n64 (by decide) (53/37:ℚ) 442554356195698852061643432855127431414061290503420112126764256569088315037371941855516346216791517476854329530761596367673877730406982594134679994521050878825073785901308906377802288525684935710912611215862399528343698820114608292074674122043792505278906061857658787351707641355377876295036474085068922465404545832779148195852560408315580218458044646331199014465255059493967799311989884622632743668340828543052392061441132588690797540184148710779436620143001791009638824671956081042928939176157028092960020490761872644653705027266877671414653039808906594121063247781277335671001625943806590561727143705999544055463685905315621172378420787307290100734261433772391343244130643182025803184269282056091374455554829557006879743917514941758421583202950190767443549127500902393592714745100172004655223404479821797639892602989475765731142448181234137430349554465586417251163851331031559633817749707415295284588639012902724083716055256730552635235502852921997674536623763921702879144391569062476457400156589312732814479863923717224266170585083496226905889471542482506782563662041097123667588859001416644875992133076205634701545129901062303371182366735733497893487115842570110439908289576262428955426163758691588637349819345703814131781057815945748467858265977726538500638336504602283963634409659795330197115729010871183091868525611249780301828423833932010842575763176408806425874888430587444222661524561972758373110755824048978820890661131590348272938537785386629287095985950913173304570305766407290447099429443172021435062646628841396088577914687484087626447201564004178274054911357671214076293919423044338827028023012951393850714670866301293558066799512794357288626975682426332738623800058758051211773936473495900692410708124817872038881985318177570082910773692268183945177171474881960926647984265323423648065592317475 j.val
  caps := ![cap_relativeHlawka330Band0Box0070_0,cap_relativeHlawka330Band0Box0070_1,cap_relativeHlawka330Band0Box0070_2,cap_relativeHlawka330Band0Box0070_3,cap_relativeHlawka330Band0Box0070_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0070_0 : ReplayLeaf 70 5 := (decodeReplayLeaf 16 3630255507526896319380562429726560161517612975703153192124892420209137263592667445788549971832734635130453876384513892043694443514185675981042994033337122172701687023110606796823111433399008169833156288387380182579205561145916689907707632884547840 (-261325570704176979/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0070_1 : ReplayLeaf 70 5 := (decodeReplayLeaf 16 3640198220313466820483689551725991838582040401537241135187574413334157575254443270733681181800415718626565489204463014764358719292918683270586335162183922360023208652311504630653970299325160203998540270219060620308829224733764281760998656805040257 (-524082612830324079/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0070_2 : ReplayLeaf 70 5 := (decodeReplayLeaf 16 3641204152803302296293298692591174960409457691216494192462030488046231442295025337598613259361862049703919763383655637624441667516134432197009017344042362644026309607818506940553381353111905165417140201153206987709262134695811996286770782228611330 (-52422742238929491/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0070_3 : ReplayLeaf 70 5 := (decodeReplayLeaf 16 3641923959751945501124551386475482287871190010364197761834330673378644497539445708662450317781650210366390686173454068284749189216573242300765202081243484637483990246632967282228474904191957776677816475217503642354078930364376994192177367611506944 (-1048662111539753613/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0070_4 : ReplayLeaf 70 5 := (decodeReplayLeaf 16 3641227256431434706011800443796954070725248495999165877135062505739692331899832765392696693927132309585926254894872686588499591334118082360854347469837133910423849955493109861603383641234797713906090297356795364709818299507075115459525021867868417 (-2096923010813238249/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0070_5 : ReplayLeaf 70 5 := (decodeReplayLeaf 16 3640088484591569807327740584786596163946433896615402904651460801662662031831483303482377426980283559464352822491235532682740673614307662732422866720322672485739403110507284489053541489747515934036457644325805546332861380052188513309578014181752961 (-2096267213530389339/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0070_6 : ReplayLeaf 70 5 := (decodeReplayLeaf 16 3641860353145519355541534257935680587023339007042414580582642434246542359788978837893624269824080069782957974765588519226988534780256779524196871095645247666740516975119361197248732969759134537784042487040950689488076434479583898302659364441456897 (-524321905931358819/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0070_7 : ReplayLeaf 70 5 := (decodeReplayLeaf 16 3641559537135029838615291254738743876936243802160907589477796193486737666021634435653099935554233243404238592632382006653398852224654832428029592667554760102766619888171777350558273785090857857395769512292885472288669044016025971453646370876064002 (-8388457460370417/2000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0070_8 : ReplayLeaf 70 5 := (decodeReplayLeaf 16 3640509429049576283823635225876487286897753656348108666775389815414450596814335767159229474893175757813823345884057131597192281373302262824916020924498796799326395209790155289819196258365306643914640601496268445419781279138347500393820934994297090 (-131031852517866837/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0070_9 : ReplayLeaf 70 5 := (decodeReplayLeaf 16 3642021844120065157924374060718706242989619325980092569474456544612666853197543874367613340519720587489704940818560486716929927635846522266182351682448246312911175610440328998026785689720066949654122308881134113082697685626595953530630543838970114 (-1048690291973970309/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0070 : ChartTree 70 5 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band0Box0070_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0070_1)
        (.leaf leaf_relativeHlawka330Band0Box0070_2)))
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band0Box0070_3)
      (.split 0 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0070_4)
            (.leaf leaf_relativeHlawka330Band0Box0070_5))
          (.leaf leaf_relativeHlawka330Band0Box0070_6))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0070_7)
            (.leaf leaf_relativeHlawka330Band0Box0070_8))
          (.leaf leaf_relativeHlawka330Band0Box0070_9))))

private def supportIndex_relativeHlawka330Band0Box0070 {n : ℕ} (start : ℕ) (h : start+n≤70)
    (j : Fin n) : Fin 70 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0070_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0070.support (supportIndex_relativeHlawka330Band0Box0070 0 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0070_through70 : ∀ j : Fin 6, ((model_relativeHlawka330Band0Box0070.support (supportIndex_relativeHlawka330Band0Box0070 64 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0070 : ∀ j, ((model_relativeHlawka330Band0Box0070.support j).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0070 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0070_through64 a
    rwa [hEq] at hValid
  by_cases ht70 : j.val<70
  · let a : Fin 6 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0070 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0070_through70 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0070_0_valid : leaf_relativeHlawka330Band0Box0070_0.Valid model_relativeHlawka330Band0Box0070 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0070) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0070_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0070_1_valid : leaf_relativeHlawka330Band0Box0070_1.Valid model_relativeHlawka330Band0Box0070 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0070) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0070_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0070_2_valid : leaf_relativeHlawka330Band0Box0070_2.Valid model_relativeHlawka330Band0Box0070 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0070) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0070_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0070_3_valid : leaf_relativeHlawka330Band0Box0070_3.Valid model_relativeHlawka330Band0Box0070 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0070) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0070_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0070_4_valid : leaf_relativeHlawka330Band0Box0070_4.Valid model_relativeHlawka330Band0Box0070 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0070) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0070_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0070_5_valid : leaf_relativeHlawka330Band0Box0070_5.Valid model_relativeHlawka330Band0Box0070 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0070) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0070_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0070_6_valid : leaf_relativeHlawka330Band0Box0070_6.Valid model_relativeHlawka330Band0Box0070 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0070) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0070_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0070_7_valid : leaf_relativeHlawka330Band0Box0070_7.Valid model_relativeHlawka330Band0Box0070 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0070) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0070_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0070_8_valid : leaf_relativeHlawka330Band0Box0070_8.Valid model_relativeHlawka330Band0Box0070 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0070) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0070_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0070_9_valid : leaf_relativeHlawka330Band0Box0070_9.Valid model_relativeHlawka330Band0Box0070 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0070) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0070_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0070 : tree_relativeHlawka330Band0Box0070.Valid model_relativeHlawka330Band0Box0070 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band0Box0070_0_valid,⟨leaf_relativeHlawka330Band0Box0070_1_valid,leaf_relativeHlawka330Band0Box0070_2_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0070_3_valid,⟨⟨⟨leaf_relativeHlawka330Band0Box0070_4_valid,leaf_relativeHlawka330Band0Box0070_5_valid⟩,leaf_relativeHlawka330Band0Box0070_6_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0070_7_valid,leaf_relativeHlawka330Band0Box0070_8_valid⟩,leaf_relativeHlawka330Band0Box0070_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0070 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0070.orders model_relativeHlawka330Band0Box0070.signs := by
    simpa only [model_relativeHlawka330Band0Box0070,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0070.orders model_relativeHlawka330Band0Box0070.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0070.orders model_relativeHlawka330Band0Box0070.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0070.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0070_0_valid
    · exact cap_relativeHlawka330Band0Box0070_1_valid
    · exact cap_relativeHlawka330Band0Box0070_2_valid
    · exact cap_relativeHlawka330Band0Box0070_3_valid
    · exact cap_relativeHlawka330Band0Box0070_4_valid
  have hExtra : model_relativeHlawka330Band0Box0070.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0070.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0070,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0070.signs i (model_relativeHlawka330Band0Box0070.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0070 p (33/10 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n64,support_relativeHlawka330Band0Box0070,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0070 valid_relativeHlawka330Band0Box0070
private def cap_relativeHlawka330Band0Box0071_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0071_0_valid : cap_relativeHlawka330Band0Box0071_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0071_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0071_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0071_1_valid : cap_relativeHlawka330Band0Box0071_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0071_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0071_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0071_4_valid : cap_relativeHlawka330Band0Box0071_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0071_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0071 : ChartReplay 64 45 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n64 (by decide) (53/37:ℚ) 2427335522791353859097170014120218476609356458577350564814201822161912497803917711636886860530425731947010632354157145549049225129251750598663378563970813642596176870298411476628028828613977552914760764063950648826934399493096185937316288233617104155673814221736510089065015058590431277104793138533842608313604998698035490986557636137054248523578124680504104449548374678162460438691385620767459317630552215790182519368306924681590119081830248637036191238119216667427536989778896201209399528872058322436890670855275398749114914422573839492255308476827699745691541667328716610365280184264356194586965902690371185548980551496935361340759649048271127906603331297565041247261551261865998865881032019510949564053532493147731566197736021199373552612565396821578892169573299489586110670606003520019146930203334653703641018424599333965505380300811202152698535628549904839585465051121155453639043539683765112592014193135019118128179724374633743881833219450829450740791608302586733486935806187713910518322200455471162478005490899830421028702053517505285512319468643569550230121417508003510160621615577700100557762439648542110704497233640844883401114006431123923208779321027918 j.val
  caps := ![cap_relativeHlawka330Band0Box0071_0,cap_relativeHlawka330Band0Box0071_1,cap_relativeHlawka330Band0Box0070_1,cap_relativeHlawka330Band0Box0070_3,cap_relativeHlawka330Band0Box0071_4,cap_relativeHlawka330Band0Box0070_0,cap_relativeHlawka330Band0Box0070_4,cap_relativeHlawka330Band0Box0070_2]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0071_0 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 3640687590060204877051687728114537789624351547517215435375760551627889206501716022024176905571227424171644869071189310216290354552309266989001126945501363840106052759770079959813014083827285016337328490207782072178557071140692133029326470357614848 (-2096612238515379073/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0071_1 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 3638479721921911539317701399989270074422210508314526756861750641019325962562001517114560621957297603665939234452099487953617344187105074748188137076196397146461265308113505679337121276363825848252914159848940738139967253992461390564920314952843520 (-2095340732974825767/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0071_2 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 3633143721512793568153319545860109267720706290338873171392162283585438397173318455656159797611604595254729868083143274547304374213551521416794043698441842687172035713214352849259095954717931472164563527247813369900071451574616863094903789581549698 (-523066964834294571/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0071_3 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 3640964442893826491707501252104229641809620769515032889379246635567878320187284625160595889490756271058206933830484360986993818134966971584429294137008106314135744696955061917796415538679959809526788861466380734561780957750635308874083276140216581 (-209677167809786159/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0071_4 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 3640449260638092490231118444878142056366213789144789864142127958568496973028097066104513738888131782759978589150731103506730733991032696781622868698267644622346929086788416060568661043145416460649510807657143622193978048183921122340407539677692162 (-262059373432274471/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0071_5 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 3641453109373417666614127206806572978774696897241575590995848890712456504413291157056744847850398771772492660382715205955106400656590507587608461255706328820862020418570322225133094625000577617360435841555262580869362402919851844593539748427104514 (-1048526563336173587/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0071_6 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 3639689080945812627608777987700411273609924735381868757883682562487043716208531995231478978647810912353950351231078441956008945402111315384453477030040063294036418670745303639062998617141126539602978367561283931237160063127334448812406326705004672 (-104801859349538857/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0071_7 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 3641936358091281304291646281536499266872302226719685375613214413012080826576420333114328034590710826596828836736856677732883432708428884693647382030549588370589921210817889891650742692924888610506891321861768820219738970213678988180441352338833664 (-1048665684461234037/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0071_8 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 3639843304826504630812068081753411230044566695242491450789790076179706166336724152483165857328225842225101669479538344957449984794544165554303647586105972544831621012450924437946005427787479429733573124578620828941938697866328094299846752853774466 (-1048063038193216611/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0071 : ChartTree 45 8 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0071_0)
          (.leaf leaf_relativeHlawka330Band0Box0071_1))
        (.leaf leaf_relativeHlawka330Band0Box0071_2))
      (.leaf leaf_relativeHlawka330Band0Box0071_3))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0071_4)
          (.leaf leaf_relativeHlawka330Band0Box0071_5))
        (.leaf leaf_relativeHlawka330Band0Box0071_6))
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0071_7)
        (.leaf leaf_relativeHlawka330Band0Box0071_8)))

private theorem support_relativeHlawka330Band0Box0071 : ∀ j, ((model_relativeHlawka330Band0Box0071.support j).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band0Box0071_0_valid : leaf_relativeHlawka330Band0Box0071_0.Valid model_relativeHlawka330Band0Box0071 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0071) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0071_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0071_1_valid : leaf_relativeHlawka330Band0Box0071_1.Valid model_relativeHlawka330Band0Box0071 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0071) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0071_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0071_2_valid : leaf_relativeHlawka330Band0Box0071_2.Valid model_relativeHlawka330Band0Box0071 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0071) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0071_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0071_3_valid : leaf_relativeHlawka330Band0Box0071_3.Valid model_relativeHlawka330Band0Box0071 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0071) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0071_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0071_4_valid : leaf_relativeHlawka330Band0Box0071_4.Valid model_relativeHlawka330Band0Box0071 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0071) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0071_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0071_5_valid : leaf_relativeHlawka330Band0Box0071_5.Valid model_relativeHlawka330Band0Box0071 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0071) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0071_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0071_6_valid : leaf_relativeHlawka330Band0Box0071_6.Valid model_relativeHlawka330Band0Box0071 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0071) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0071_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0071_7_valid : leaf_relativeHlawka330Band0Box0071_7.Valid model_relativeHlawka330Band0Box0071 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0071) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0071_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0071_8_valid : leaf_relativeHlawka330Band0Box0071_8.Valid model_relativeHlawka330Band0Box0071 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0071) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0071_8 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0071 : tree_relativeHlawka330Band0Box0071.Valid model_relativeHlawka330Band0Box0071 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0071_0_valid,leaf_relativeHlawka330Band0Box0071_1_valid⟩,leaf_relativeHlawka330Band0Box0071_2_valid⟩,leaf_relativeHlawka330Band0Box0071_3_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0071_4_valid,leaf_relativeHlawka330Band0Box0071_5_valid⟩,leaf_relativeHlawka330Band0Box0071_6_valid⟩,⟨leaf_relativeHlawka330Band0Box0071_7_valid,leaf_relativeHlawka330Band0Box0071_8_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0071 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0071.orders model_relativeHlawka330Band0Box0071.signs := by
    simpa only [model_relativeHlawka330Band0Box0071,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0071.orders model_relativeHlawka330Band0Box0071.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0071.orders model_relativeHlawka330Band0Box0071.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0071.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0071_0_valid
    · exact cap_relativeHlawka330Band0Box0071_1_valid
    · exact cap_relativeHlawka330Band0Box0070_1_valid
    · exact cap_relativeHlawka330Band0Box0070_3_valid
    · exact cap_relativeHlawka330Band0Box0071_4_valid
    · exact cap_relativeHlawka330Band0Box0070_0_valid
    · exact cap_relativeHlawka330Band0Box0070_4_valid
    · exact cap_relativeHlawka330Band0Box0070_2_valid
  have hExtra : model_relativeHlawka330Band0Box0071.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0071.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0071,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0071.signs i (model_relativeHlawka330Band0Box0071.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0071 p (33/10 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n64,support_relativeHlawka330Band0Box0071,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0071 valid_relativeHlawka330Band0Box0071
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(53/16 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0070 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0071 p ha hb X h he ht

#print axioms solution
