-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.upChar_of_upFLaw_RR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:02:31.830981+00:00
-- url     : https://prove2.me/submissions/f1009b89-5bcb-4591-8b1a-4600b402ef4f

import Definitions.hex_3d.hex_c8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrS
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
import Definitions.hex_4a.hex_28.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrEF
import Definitions.hex_d1.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrPlB
import Definitions.hex_05.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePEmbIntSt
import Definitions.hex_90.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_CharacterHypothesisUnramified
import Theorems.hex_d0.hex_61.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_isUnit_RR
import Theorems.hex_25.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_v_of_isUnit_RR
import Theorems.hex_e5.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_eigFreeSt_holds
import Theorems.hex_e6.hex_83.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_eigIn_of_free
import Theorems.hex_09.hex_62.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_placeSt_of_X
import Theorems.hex_19.hex_ff.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_ringPkSt_holds
import Theorems.hex_a7.hex_ba.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_upChar_of_upFLaw
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open Formalism.IncomingBounds CharacteristicFromRanks ValuationFitting
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
variable {C : Type} [Field C] [CharZero C] {V : VF C} {OE : Type} [CommRing OE] [StarRing OE] {dd : ℕ} {d : ℕ} [NeZero d]
  {I : Fin 2 → Type} [∀ g, Fintype (I g)]
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution [IsDedekindDomain OE] [CharZero OE] [Module.Free ℤ OE] [Module.Finite ℤ OE]
    (hPlace : Pl.PlaceCriterionOfIdempotent)
    (Y : FBChart C V OE dd) (p : PairData Y d I) (hr : (Y.raw p).RankHyp) (Hc : ∀ g, (Y.raw p).CartHyp V g)
    (T : Type) [CommRing T] (FT : Fin dd → PS T 2 dd)
    (actT : OE → Fin dd → PS T 1 dd) (hL : UpFLaw V.l T OE dd FT actT)
    (i0 : T →+* C) (hint : ∀ t, V.Ge 0 (i0 t)) (hloc : ∀ t, V.v (i0 t) = 0 → IsUnit t)
    (hF : ∀ i, Y.B.G.F i = MvPowerSeries.map i0 (FT i))
    (hact : ∀ a i, Y.B.A.act a i = MvPowerSeries.map i0 (actT a i))
    (hdisc : ¬ ((V.l : ℤ) ∣ Algebra.discr ℤ (Module.Free.chooseBasis ℤ OE))) : UPCharSt Y p Hc := by
  obtain ⟨P⟩ := ringPkSt_holds C V Y.cpl
  let _ := P.loc
  let _ := P.alg
  have : Fact ¬IsUnit ((V.l : ℕ) : V.RR) := ⟨P.nonunit⟩
  have := P.cpl
  let iota : T →+* V.RR := i0.codRestrict V.RR hint
  have hcomp : ∀ {n : ℕ} (f : PS T n dd), toC (C := C) (MvPowerSeries.map iota f) = MvPowerSeries.map i0 f := by
    intro n f
    ext mu
    simp only [MvPowerSeries.coeff_map]
    rfl
  let emR : Fin 2 → ZMod d → OE →+* V.RR := fun g a => (p.em g a).codRestrict V.RR (p.em_int g a)
  have hem : ∀ g a x, algebraMap V.RR C (emR g a x) = p.em g a x := fun _ _ _ => rfl
  have hlocI : IsLocalHom iota := ⟨fun t ht => hloc t (v_of_isUnit_RR ht)⟩
  have hlm : ((V.l : ℕ) : V.RR) ∈ maximalIdeal V.RR := (mem_maximalIdeal _).2 P.nonunit
  have hPl : ∀ g, PlaceIn V.l OE V.RR d (emR g) := by
    intro g
    refine placeSt_of_X hPlace V.l OE V.RR hlm hdisc d (emR g) (fun a x => P.mm _ ?_) (fun a a' haa => ?_) ?_
    · exact p.em_frob g a x
    · obtain ⟨x, hx⟩ := p.em_sep (g, a) (g, a') (fun h => haa (Prod.mk.inj h).2)
      exact ⟨x, fun hm => (mem_maximalIdeal _).1 hm (isUnit_RR hx)⟩
    · obtain ⟨ε, h1, h2, h3⟩ := p.em_unr g
      refine ⟨ε, h1, fun a => P.mm _ (h2 a), fun x hx => h3 x fun a => ?_⟩
      have h4 : (0 : WithTop ℝ) ≤ V.v (p.em g a x) := p.em_int g a x
      exact lt_of_le_of_ne h4 fun h5 => (mem_maximalIdeal _).1 (hx a) (isUnit_RR (x := emR g a x) h5.symm)
  have hEig : EigIn p V.RR (fun a i => MvPowerSeries.map iota (actT a i)) emR :=
    eigIn_of_free eigFreeSt_holds p P.vm P.int (fun x hx => ⟨⟨x, hx⟩, rfl⟩) (fun x => x.2) _
      (fun a i => by rw [hcomp]; exact hact a i) emR hem
  exact upChar_of_upFLaw Y p hr Hc P.vm V.RR P.tie P.int P.pos P.lt (fun x hx => P.mm x hx) T FT actT hL
    iota hlocI (fun i => by rw [hcomp]; exact hF i) emR hem hPl hEig
end Formalism.L2.FormalSeriesBounds.UpFBr
