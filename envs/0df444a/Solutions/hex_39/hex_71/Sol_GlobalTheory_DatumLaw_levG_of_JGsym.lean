-- Prove2me | solution 1 for GlobalTheory.DatumLaw.levG_of_JGsym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:28:28.783562+00:00
-- url     : https://prove2.me/submissions/22b940bc-a0ea-425b-9357-603891fa26e2

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_82.hex_9a.Thm_GlobalTheory_DatumLaw_ent_div
import Theorems.hex_59.hex_bc.Thm_GlobalTheory_DatumLaw_ent_col
import Theorems.hex_f3.hex_ed.Thm_GlobalTheory_DatumLaw_ent_int
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_9e.hex_67.Thm_GlobalTheory_SymLevelInv_symIdx_cases
import Theorems.hex_4d.hex_e8.Thm_GlobalTheory_SymLevelInv_symmetricBlockBoundary_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable {k₀ n c : ℕ} {ex : ℕ → ℕ}
namespace GlobalTheory.DatumLaw
theorem _root_.solution {rS r t : ℕ} (hk : k₀ ≤ n) (hS : k₀ + rS < r) (hr : r ≤ n + c) {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hg : g ∈ JGsym P (qOf P) k₀ rS r t n c) :
    LevG P k₀ rS r t (n + c) (entB (qOf P) k₀ c n c n (fun i => i + 1) (fun i => i + 1) g.toLinearMap) := by
  refine ⟨ent_int hg.1, fun p' hp' => ?_, fun i p p' h1 h2 h3 => ?_⟩
  · have h0 := (hg.2.2 (symIdx k₀ rS p') (symIdx_lt hS.le hp')).2
    unfold bvecS at h0
    rw [symIdxInv_symIdx] at h0
    have h := fun p hp hD => ent_col (p := p) (D := fun l => bd5 k₀ rS (symIdx k₀ rS p') ≤ symIdx k₀ rS l) hk h0 hp (by omega) hD
    have e2 := SymLevelInv.symIdx_cases k₀ rS p'
    have e3 := SymLevelInv.symmetricBlockBoundary_cases k₀ rS (symIdx k₀ rS p')
    refine ⟨(h p' (by omega) (by omega)).trans (if_pos rfl), fun p hp hne hz => (h p hp ?_).trans (if_neg hne)⟩
    have e1 := SymLevelInv.symIdx_cases k₀ rS p
    unfold Zs at hz
    omega
  · have e1 := SymLevelInv.symIdx_cases k₀ rS p
    have e2 := SymLevelInv.symIdx_cases k₀ rS p'
    have e3 := SymLevelInv.symmetricBlockBoundary_cases k₀ rS (r + i * t)
    exact ent_div (D := fun l => bd5 k₀ rS (r + i * t) ≤ symIdx k₀ rS l) hk (hg.2.1 _ ⟨i, rfl⟩) h2 (by omega)
      (by omega) (by omega)
end GlobalTheory.DatumLaw
