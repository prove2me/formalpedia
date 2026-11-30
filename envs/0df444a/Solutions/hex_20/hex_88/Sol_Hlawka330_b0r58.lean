-- Prove2me | solution 1 for Hlawka330.b0r58
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:33:14.571142+00:00
-- url     : https://prove2.me/submissions/9813f958-bd3f-4173-9848-8ba8d1d89264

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

def gridExponentsRelative267d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223838349296, 10223838349299), (10449154829856, 10449154829859), (10675936584281, 10675936584284),
  (10904171057878, 10904171057881), (11133845987178, 11133845987181), (11364949389037, 11364949389040), (11597469550306, 11597469550309),
  (11831395018019, 11831395018022), (12066714590068, 12066714590071), (12303417306333, 12303417306336), (12541492440254, 12541492440257),
  (12780929490788, 12780929490791), (13021718174758, 13021718174761), (13263848419553, 13263848419556), (13507310356167, 13507310356170),
  (13752094312547, 13752094312550), (13998190807244, 13998190807247), (14245590543344, 14245590543347), (14494284402666, 14494284402669),
  (14744263440204, 14744263440207), (14995518878811, 14995518878814), (15248042104108, 15248042104111), (15501824659604, 15501824659607),
  (15756858242010, 15756858242013), (16013134696757, 16013134696760), (16270646013682, 16270646013685), (16529384322894, 16529384322897),
  (16789341890797, 16789341890800), (17050511116271, 17050511116274), (17312884526999, 17312884527002), (17576454775935, 17576454775938),
  (17841214637903, 17841214637906), (18107157006327, 18107157006330), (18374274890073, 18374274890076), (18642561410418, 18642561410421),
  (18912009798121, 18912009798124), (19182613390598, 19182613390601), (19454365629205, 19454365629208), (19727260056606, 19727260056609),
  (20001290314240, 20001290314243), (20276450139874, 20276450139877), (20552733365236, 20552733365239), (20830133913731, 20830133913734),
  (21108645798234, 21108645798237), (21388263118950, 21388263118953), (21668980061358, 21668980061361), (21950790894202, 21950790894205),
  (22233689967567, 22233689967570), (22517671711002, 22517671711005), (22802730631709, 22802730631712), (23088861312786, 23088861312789),
  (23376058411532, 23376058411535), (23664316657790, 23664316657793), (23953630852354, 23953630852357), (24243995865422, 24243995865425),
  (24535406635087, 24535406635090), (24827858165882, 24827858165885), (25121345527368, 25121345527371), (25415863852753, 25415863852756),
  (25711408337566, 25711408337569), (26007974238360, 26007974238363), (26305556871450, 26305556871453), (26604151611697, 26604151611700),
  (26903753891316, 26903753891319)
]

def supportGridRelative267d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative267d80n64[i.val]!⟩

theorem supportGridValidRelative267d80n64 : supportGridRelative267d80n64.Valid (267/187:ℚ) (267/187:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (133/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1158931039239/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1597519321507/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6158931039239/5000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6158931039239/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(133/40:ℚ)) ⟨6158931039239, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2783076279997/2000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2783076279997/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(133/40:ℚ)) ⟨2783076279997, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (133/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(176732719/146300000:ℚ),(645793089/292600000:ℚ),(22401/31250:ℚ),(1158931039239/5000000000000:ℚ),(1597519321507/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0580_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0580_0_valid : cap_relativeHlawka330Band0Box0580_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0580_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0580_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(119493/50000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0580_1_valid : cap_relativeHlawka330Band0Box0580_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0580_1) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0580_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(298231/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0580_2_valid : cap_relativeHlawka330Band0Box0580_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0580_2) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0580_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(238821/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0580_3_valid : cap_relativeHlawka330Band0Box0580_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0580_3) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0580_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2488074228493/2500000000000:ℚ),(2147027/100000000:ℚ),(2147027/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0580_4_valid : cap_relativeHlawka330Band0Box0580_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0580_4) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0580 : ChartReplay 64 90 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n64 (by decide) (267/187:ℚ) 50313373614662844085714630838532136290623795117803448512569268090814171922545424000706720776694586128842237193554637045583140655945608436621135786221461365718437255574211079327389960231042876085717323820142854883800947867381973065529876274033742118179283165334962586443039087294393542048680794598852397019053758183292407522359950140381871243499069843948299691364568712276547640169338910030845669797527973198874307187439102573384261112571997041286105742340187357179653405103284152899649823223587129093358930402264390018643397948804084968754999306012760699580880832404880385982449340109042008793599331932582166696508802766080153645182164644307056519933136340909637716191279564673311859808989764190852312317118448601342534222851869216739233952303935679630794296255729495710383258917512750124102456183704009025691342712726582669024294957332762401745619467693263911661213534640628341404643177995938538770521756476056589393016944273667493029628260249256710519277998608210134994634838793243782711346012061916118594337183030520772490349574538915343416576320947191608851733487627757580401469616201887681013032786371152024357359407132393852359382054466052733519116387219615866969235502332071804029117107840566904512762444542482399252967556202676823181911348028313776106197188261571529956464531108283399096948738339815975201183069148317634352531990569627504175841052880574033507828296562167470222900487577731216628895409984326630633179433364840205543116273023283076492126965744130860351904465088942710114715058570408011337708640085992287573586163086195995814596392158392464390146453018011540838538219787278082802542666952208123127869304151650030842280828620621897302441167135419990890830035829763616704575634350613719237371059090299000659613913479050556325643803922164093672603825344083673668355252113119703879830925929977712706238220965946966954002533347799837543822358234357721405777342751840927031683347008829059499861361116276719646551742953772011446274704107552069481853897596452557453030244827488543480558810000989758199324091686941604115553231676240089807529990914892359292354880707355214860332730523203356714566240360441382911604267676576936758345871834345695617749939314881791455885084853510785954046955906230017105735896894457844806748598827093896662475002929595386587010669075115023591318037147110084667589601513836411910186955042 j.val
  caps := ![cap_relativeHlawka330Band0Box0580_0,cap_relativeHlawka330Band0Box0580_1,cap_relativeHlawka330Band0Box0580_2,cap_relativeHlawka330Band0Box0580_3,cap_relativeHlawka330Band0Box0580_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0580_0 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3677365862996996416655279793428574312725741100123221855145154886127051530861096798963681246212133720191851291007147628881568117577152288990868672507633570858390854316363103803410104753527560543333634491963874528531661520845234081883656693956677888 (-619649160205024010192589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0580_1 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3687733635656732383107145138656236534781962360118308592195559575975847949338558188164771473072896157283290928923382979908501596227977442760245378030651903426452243750952627163333460954234749100473241545397012067336506184625649321476327462172561664 (-621396171258968662587411/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0580_2 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3686743357372655452295139846695764959705131747415767324773236281784683025387595894033528387982853014944586132513154624668866053180095407586243586811553929335254259267169149302918760648234810516256358583493149513198654545299300134686971729589887105 (-31061465297039572503/7315000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0580_3 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3687715793508737900218606635725958773691658367844833006685545663635720282823280854288510434185665551855194064451645206452804116515747834737835932061459182079939112197154828935817584720257729244386521776455657596791866500833207551346582035507646722 (-621393168351701191707411/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0580_4 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3687798127858824954338359117975973816523379403697421756108413463519785184966073918680934251577781745004293012633970538601231799458837358705714876198112425401417757225784875435715081254088292180722849100251259938721367959042418316039089733359505537 (-621407030006297071052589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0580_5 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3686811522192072457061249534302222987481658805227669840020936635934806197522446510064612465603630745118698695464134487973373664372296199324705637106397017743985405625282000806094035370768480330405848399973765901655105034210694653300886671502459009 (-155310196884554727938691/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0580_6 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3686713429448501729592945654451727792140582677273868791496498137468996428733150103339575063736858896688351290575629281226969707717044423153284751137780043658069827348957893234544045382686746568483385089476797092023779656558264447948379648153751681 (-621224259578606140742589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0580_7 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3686402116524666092459197339591029790597978865719893715575286394886202759358626726505017953087384428635168307958166959932716614867056077656989919162597267312152667869523973898410642930719580086800129788569016040495033284954679588635368631868539009 (-155292950318267763696309/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0580_8 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3688254287768055551653148834165382127488880261034494125051711362777357234288404067645891224738635817188534442344053847498059106086058483240608807126311977837776231504222551350340513379232099931182258266958559544243099796428857538248029206759018754 (-621483898141222565787411/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0580_9 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3687277345512844176517761888545623182623795216563350101331863676026466721892460257507657269949904246445940215111459331926331318743951343273650735422689083057425599836560300450812786555069303990680022873797905725520093387041393985593493384106021122 (-621319287227682686312589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0580_10 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3686961708798400723478864339959617956717200927132797250353601417947942387248532002596813187437755692521565393115024337166267765814778237336012161610948744618184554520289046621809192702138179745909268725046487957841404837092201644880235778723221762 (-310633044568023761479971/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0580_11 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3686741455946664740793827306325587580934474614948983437943167367168845368981493869606641315502874254235582377641204744793671103237005914022230038659541228762043402114808406529721644616855245244212393745959059981901883862613196146840769512827195650 (-77653623250239985774941/18287500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0580 : ChartTree 90 5 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0580_0)
      (.leaf leaf_relativeHlawka330Band0Box0580_1))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0580_2)
        (.leaf leaf_relativeHlawka330Band0Box0580_3))
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0580_4)
            (.leaf leaf_relativeHlawka330Band0Box0580_5))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0580_6)
            (.leaf leaf_relativeHlawka330Band0Box0580_7)))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0580_8)
            (.leaf leaf_relativeHlawka330Band0Box0580_9))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0580_10)
            (.leaf leaf_relativeHlawka330Band0Box0580_11)))))

private def supportIndex_relativeHlawka330Band0Box0580 {n : ℕ} (start : ℕ) (h : start+n≤90)
    (j : Fin n) : Fin 90 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0580_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0580.support (supportIndex_relativeHlawka330Band0Box0580 0 (by decide) j)).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0580_through90 : ∀ j : Fin 26, ((model_relativeHlawka330Band0Box0580.support (supportIndex_relativeHlawka330Band0Box0580 64 (by decide) j)).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0580 : ∀ j, ((model_relativeHlawka330Band0Box0580.support j).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0580 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0580_through64 a
    rwa [hEq] at hValid
  by_cases ht90 : j.val<90
  · let a : Fin 26 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0580 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0580_through90 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0580_0_valid : leaf_relativeHlawka330Band0Box0580_0.Valid model_relativeHlawka330Band0Box0580 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0580) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0580_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0580_1_valid : leaf_relativeHlawka330Band0Box0580_1.Valid model_relativeHlawka330Band0Box0580 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0580) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0580_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0580_2_valid : leaf_relativeHlawka330Band0Box0580_2.Valid model_relativeHlawka330Band0Box0580 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0580) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0580_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0580_3_valid : leaf_relativeHlawka330Band0Box0580_3.Valid model_relativeHlawka330Band0Box0580 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0580) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0580_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0580_4_valid : leaf_relativeHlawka330Band0Box0580_4.Valid model_relativeHlawka330Band0Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band0Box0580_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0580_5_valid : leaf_relativeHlawka330Band0Box0580_5.Valid model_relativeHlawka330Band0Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0580_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0580_6_valid : leaf_relativeHlawka330Band0Box0580_6.Valid model_relativeHlawka330Band0Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band0Box0580_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0580_7_valid : leaf_relativeHlawka330Band0Box0580_7.Valid model_relativeHlawka330Band0Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band0Box0580_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0580_8_valid : leaf_relativeHlawka330Band0Box0580_8.Valid model_relativeHlawka330Band0Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0580_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0580_9_valid : leaf_relativeHlawka330Band0Box0580_9.Valid model_relativeHlawka330Band0Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0580_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0580_10_valid : leaf_relativeHlawka330Band0Box0580_10.Valid model_relativeHlawka330Band0Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band0Box0580_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0580_11_valid : leaf_relativeHlawka330Band0Box0580_11.Valid model_relativeHlawka330Band0Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0580_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0580 : tree_relativeHlawka330Band0Box0580.Valid model_relativeHlawka330Band0Box0580 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band0Box0580_0_valid,leaf_relativeHlawka330Band0Box0580_1_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0580_2_valid,leaf_relativeHlawka330Band0Box0580_3_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0580_4_valid,leaf_relativeHlawka330Band0Box0580_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0580_6_valid,leaf_relativeHlawka330Band0Box0580_7_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0580_8_valid,leaf_relativeHlawka330Band0Box0580_9_valid⟩,⟨leaf_relativeHlawka330Band0Box0580_10_valid,leaf_relativeHlawka330Band0Box0580_11_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0580 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0580.orders model_relativeHlawka330Band0Box0580.signs := by
    simpa only [model_relativeHlawka330Band0Box0580,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0580.orders model_relativeHlawka330Band0Box0580.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0580.orders model_relativeHlawka330Band0Box0580.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0580.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0580_0_valid
    · exact cap_relativeHlawka330Band0Box0580_1_valid
    · exact cap_relativeHlawka330Band0Box0580_2_valid
    · exact cap_relativeHlawka330Band0Box0580_3_valid
    · exact cap_relativeHlawka330Band0Box0580_4_valid
  have hExtra : model_relativeHlawka330Band0Box0580.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0580.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0580,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0580.signs i (model_relativeHlawka330Band0Box0580.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0580 p (133/40 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n64,support_relativeHlawka330Band0Box0580,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0580 valid_relativeHlawka330Band0Box0580
private def cap_relativeHlawka330Band0Box0581_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0581_3_valid : cap_relativeHlawka330Band0Box0581_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0581_3) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0581_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(298231/25000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0581_6_valid : cap_relativeHlawka330Band0Box0581_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0581_6) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0581 : ChartReplay 64 44 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n64 (by decide) (267/187:ℚ) 68780680767931907197788696826855792041599317661422029691553830300254377710868783676085927105681791483506772810804739944866567490528705312637860959861614146805938415098104211642181362977272851923606304717669467533397768226821899291684474849443087040404932872854360084474512356440124862360119627213726437148820819391842402299971647525176477266636833942287359627326270273354732432360622284112792670224921225173813923639622260566704484439756817793462443721948225645209214367684758095297011529534844820110275399243383770208144725495665663523432324793841244117843002252547542866086619446465194940889265510670689489513510833237676387161351232960284396920909306388124326045192025474847010202339644673124868057558300530990458246336244778844962812908884427327400192595352954931618024636879663677900403261588153138449738108968699275743687150979402133381345698540829659052982373710134575048132451563159905922681747973108196042189909652783579082183425991418946468667839062108970790601433571475248329720852390828178958418677972190104683832189527303904863386713045615052910961645404543277005620047168321874379348026208226801895394444837140044573123322747 j.val
  caps := ![cap_relativeHlawka330Band0Box0580_1,cap_relativeHlawka330Band0Box0580_2,cap_relativeHlawka330Band0Box0580_0,cap_relativeHlawka330Band0Box0581_3,cap_relativeHlawka330Band0Box0580_3,cap_relativeHlawka330Band0Box0580_4,cap_relativeHlawka330Band0Box0581_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0581_0 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3688235768399845607792082006491575643042349480385825449112529308933879803822595823631749161564007270923090372951364414660174645059957514914907811620969746981207523440738288535644047586008996862055303589518360154244345390992599823648064757424132352 (-62148077541623771067/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0581_1 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3675351263089530689155167332187392911405845678950129403219436439710932096667316474427963399139376087086561659427695067624070575704513749636175713468959325921718928982692526421833896978759251242646975811977068716444131024834422899205982697694511232 (-619309688966356777212589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0581_2 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3687254189790849432235657344822380807848173977565471501036263341222665904126401471304578754725689757252219352750944544368739185994482521591649108591925775972228891369161425007513710664311561409633353407330871352362463865462164106876955472273019138 (-310657695286595753687589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0581_3 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3687226736325176640593133701175714628411883223709143944309563607943017008469999581535450766682482597589019734851874035505488434921090273441692989122477058277255229127437338447199185303750990101523254066801156856562618625361219195293493292971528448 (-62131074661231757397/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0581_4 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3687785338815518376187059611710678299149346100466454870031096013867712379217032539178028916412946874579618815771491464067588468373374740164268306762419025165243549158754843477383195166188752793452579040238361287548494570787075596638655964402356480 (-24856195059109018131687/5852000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0581_5 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3684766291093306078441479840373042263462094321891762615024028580776897376988408149845258147590182169023000743426939369873700019696997836446797140836446853150049348081742078711388129564432614719970470310099655418599031620316211598865161793806831744 (-620896164254455124012589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0581_6 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3688311408688568586985905944246479015742437979433111341915431472467981720515223322562335948375158835884723503931437086637707108455768281061140571931388215975716725899478991763753641523730375025138848281140850610381326638311931981708859140134342912 (-621493531710213575082589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0581_7 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3684500951003354635856457140787268973375657232216930081770622279234888813081176169919847978182021111384284174531426384966796979776613329989393225052061883414629072925607326388665070764052435407097450832947693509026545731338116910054740354976858240 (-620851459105121037747411/146300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0581 : ChartTree 44 7 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0581_0)
        (.leaf leaf_relativeHlawka330Band0Box0581_1))
      (.leaf leaf_relativeHlawka330Band0Box0581_2))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0581_3)
          (.leaf leaf_relativeHlawka330Band0Box0581_4))
        (.leaf leaf_relativeHlawka330Band0Box0581_5))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0581_6)
        (.leaf leaf_relativeHlawka330Band0Box0581_7)))

private theorem support_relativeHlawka330Band0Box0581 : ∀ j, ((model_relativeHlawka330Band0Box0581.support j).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band0Box0581_0_valid : leaf_relativeHlawka330Band0Box0581_0.Valid model_relativeHlawka330Band0Box0581 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0581) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0581_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0581_1_valid : leaf_relativeHlawka330Band0Box0581_1.Valid model_relativeHlawka330Band0Box0581 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0581) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0581_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0581_2_valid : leaf_relativeHlawka330Band0Box0581_2.Valid model_relativeHlawka330Band0Box0581 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0581) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0581_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0581_3_valid : leaf_relativeHlawka330Band0Box0581_3.Valid model_relativeHlawka330Band0Box0581 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0581) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0581_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0581_4_valid : leaf_relativeHlawka330Band0Box0581_4.Valid model_relativeHlawka330Band0Box0581 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0581) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0581_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0581_5_valid : leaf_relativeHlawka330Band0Box0581_5.Valid model_relativeHlawka330Band0Box0581 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0581) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0581_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0581_6_valid : leaf_relativeHlawka330Band0Box0581_6.Valid model_relativeHlawka330Band0Box0581 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0581) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band0Box0581_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0581_7_valid : leaf_relativeHlawka330Band0Box0581_7.Valid model_relativeHlawka330Band0Box0581 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0581) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0581_7 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0581 : tree_relativeHlawka330Band0Box0581.Valid model_relativeHlawka330Band0Box0581 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band0Box0581_0_valid,leaf_relativeHlawka330Band0Box0581_1_valid⟩,leaf_relativeHlawka330Band0Box0581_2_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0581_3_valid,leaf_relativeHlawka330Band0Box0581_4_valid⟩,leaf_relativeHlawka330Band0Box0581_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0581_6_valid,leaf_relativeHlawka330Band0Box0581_7_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0581 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0581.orders model_relativeHlawka330Band0Box0581.signs := by
    simpa only [model_relativeHlawka330Band0Box0581,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0581.orders model_relativeHlawka330Band0Box0581.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0581.orders model_relativeHlawka330Band0Box0581.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0581.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0580_1_valid
    · exact cap_relativeHlawka330Band0Box0580_2_valid
    · exact cap_relativeHlawka330Band0Box0580_0_valid
    · exact cap_relativeHlawka330Band0Box0581_3_valid
    · exact cap_relativeHlawka330Band0Box0580_3_valid
    · exact cap_relativeHlawka330Band0Box0580_4_valid
    · exact cap_relativeHlawka330Band0Box0581_6_valid
  have hExtra : model_relativeHlawka330Band0Box0581.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0581.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0581,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0581.signs i (model_relativeHlawka330Band0Box0581.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0581 p (133/40 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n64,support_relativeHlawka330Band0Box0581,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0581 valid_relativeHlawka330Band0Box0581
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (133/40 : ℝ)≤p) (hb : p≤(267/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0580 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0581 p ha hb X h he ht

#print axioms solution
