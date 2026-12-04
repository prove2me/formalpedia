-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.exists_iso_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:21:42.250684+00:00
-- url     : https://prove2.me/submissions/d16a6f88-4f99-4663-9108-94eedfbbfee4

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution {Y : Scheme.{0}} {A L : LB Y} {τ : Type} (t : τ → A.Sec) (s : τ → L.Sec)
    (c : A.ι → τ) (h1 : ∀ a, (t (c a)).f a = 1) (h2 : ∀ a, A.U a ≤ nonzeroLocus (s (c a)))
    (h3 : ∀ a k j, resG Y (inf_le_left : L.U k ⊓ A.U a ≤ L.U k) ((s j).f k) =
      resG Y inf_le_left ((s (c a)).f k) * resG Y inf_le_right ((t j).f a)) :
    ∃ w : LB.Iso A L, w.IsGen ∧ ∀ j, SecMaps w (t j) (s j) := by
  let w : LB.Iso A L := ⟨fun p => (isUnit_resG_sec (s (c p.2)) p.1 (inf_le_right.trans (h2 p.2)) inf_le_left).unit⟩
  refine ⟨w, ?_, fun j => ?_⟩
  · rintro ⟨p, q⟩ ⟨p', q'⟩
    have hp : L.U p ⊓ A.U q ⊓ (L.U p' ⊓ A.U q') ≤ L.U p := inf_le_left.trans inf_le_left
    have hq : L.U p ⊓ A.U q ⊓ (L.U p' ⊓ A.U q') ≤ A.U q := inf_le_left.trans inf_le_right
    have hp' : L.U p ⊓ A.U q ⊓ (L.U p' ⊓ A.U q') ≤ L.U p' := inf_le_right.trans inf_le_left
    have hq' : L.U p ⊓ A.U q ⊓ (L.U p' ⊓ A.U q') ≤ A.U q' := inf_le_right.trans inf_le_right
    have key : res (le_inf hp hq) (@id (Γ(Y, L.U p ⊓ A.U q)ˣ) (w.s (p, q))) *
        res (le_inf hq hq') (A.g q q') = res (le_inf hp hp') (L.g p p') *
          res (le_inf hp' hq') (@id (Γ(Y, L.U p' ⊓ A.U q')ˣ) (w.s (p', q'))) := by
      refine Units.ext ?_
      change resG Y (le_inf hp hq) (resG Y inf_le_left ((s (c q)).f p)) * resG Y (le_inf hq hq') (A.g q q').val =
        resG Y (le_inf hp hp') (L.g p p').val * resG Y (le_inf hp' hq') (resG Y inf_le_left ((s (c q')).f p'))
      rw [resG_resG, resG_resG, ← sec_compat _ p p' hp hp']
      have e1 := congrArg (resG Y (le_inf hp hq)) (h3 q p (c q'))
      rw [map_mul, resG_resG, resG_resG, resG_resG] at e1
      have e2 := sec_compat (t (c q')) q q' hq hq'
      rw [h1 q', map_one, mul_one] at e2
      rw [e1, e2]
    change res (le_inf hp hq) (@id (Γ(Y, L.U p ⊓ A.U q)ˣ) (w.s (p, q))) =
      res (le_inf hp hp') (L.g p p') * (res (le_inf hq hq') (A.g q q'))⁻¹ *
        res (le_inf hp' hq') (@id (Γ(Y, L.U p' ⊓ A.U q')ˣ) (w.s (p', q')))
    rw [mul_right_comm, ← key, mul_inv_cancel_right]
  · rintro ⟨k, a⟩
    exact h3 a k j
end GlobalTheory.CompanionTheory.FormalAlg
