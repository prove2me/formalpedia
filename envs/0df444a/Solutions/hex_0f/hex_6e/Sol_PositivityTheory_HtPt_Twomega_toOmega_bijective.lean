-- Prove2me | solution 1 for PositivityTheory.HtPt.Twomega.toOmega_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:54:17.851462+00:00
-- url     : https://prove2.me/submissions/c301c5dd-c254-4a18-b4ce-f727a15c57db

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_fc.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twomega
import Theorems.hex_8c.hex_38.Thm_PositivityTheory_HtPt_Twomega_eq_zero_of_cong
import Theorems.hex_a9.hex_df.Thm_PositivityTheory_HtPt_Twomega_exists_lim
import Theorems.hex_6e.hex_dd.Thm_PositivityTheory_HtPt_Twomega_toOmega_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twomega
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
variable {p : ℕ} {O : Type} [CommRing O] {La : Type} [AddCommGroup La]
  {L : Type} [AddCommGroup L] [Module O L] (X : OrdTower p O La L)
variable [Fact p.Prime] {X} {G : PDivGroup p O} {e : ∀ n, G.A n ≃ₐ[O] X.A n} {τ : La →+ G.Tate}
namespace PositivityTheory.HtPt.Twomega
theorem _root_.solution (hO : IsAdicComplete (Ideal.span {(p : O)}) O) [Module.Free O L] [Module.Finite O L]
    (hre : X.Realises G e τ) : Function.Bijective (toOmega hre) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w hw
    refine eq_zero_of_cong hO w fun n => ?_
    have h0 : dUnit O (0 : G.A n) = 0 := map_zero _
    have h1 : cls e n w = 0 := congrArg (fun x : G.omega => x.1 n) hw
    exact (X.der_unique n _ 0 w ((dUnit_eq_zero_iff hre n 0).1 h0)).1
      ((dUnit_eq_cls hre n 0 w).1 (h0.trans h1.symm))
  · intro ω
    choose a ha using fun n => AugCot.d_surjective _ (ω.1 n)
    choose w hw using fun n => X.der_ex n (e n (a n)).1 (e n (a n)).2
    obtain ⟨W, hW⟩ := exists_lim hO w fun n => by
      refine (X.der_unique n _ _ _ (hw n)).1 ?_
      refine (dUnit_eq_iff hre n _ _ _ (der_res hre n _ _ (hw (n + 1)))).1 ?_
      rw [← cotMap_d, dUnit, dUnit, ha, ha]
      exact (ω.2 n).symm
    refine ⟨W, Subtype.ext (funext fun n => ?_)⟩
    rw [toOmega_val, ← ha, eq_comm]
    exact (dUnit_eq_cls hre n _ W).2 ((X.der_unique n _ _ _ (hw n)).2 (hW n))
end PositivityTheory.HtPt.Twomega
