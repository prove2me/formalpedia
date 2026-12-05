-- Prove2me | solution 1 for GlobalTheory.IsoCompl.annih_step
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:51.051523+00:00
-- url     : https://prove2.me/submissions/ac93b981-804d-4047-a671-8f136ff1c6c8

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_61.hex_67.Thm_GlobalTheory_IsoCompl_hO_add_right
import Theorems.hex_4c.hex_14.Thm_GlobalTheory_IsoCompl_hO_emb_eq_zero
import Theorems.hex_b6.hex_69.Thm_GlobalTheory_IsoCompl_hO_proj
import Theorems.hex_d3.hex_c3.Thm_GlobalTheory_IsoCompl_hO_sub_left
import Theorems.hex_8c.hex_2f.Thm_GlobalTheory_IsoCompl_hO_sub_right
import Theorems.hex_42.hex_b3.Thm_GlobalTheory_IsoMean_cplx_rat
import Theorems.hex_6c.hex_ba.Thm_GlobalTheory_MixModel_symplO_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
open GlobalTheory.MixModel
theorem solution {D : D7} (V W : HSp D) {a b k : ℕ} (P : Matrix (Fin W.rank) (Fin a) D.host.E)
    (Q : Matrix (Fin b) (Fin V.rank) D.host.E) (P' : Matrix (Fin a) (Fin W.rank) D.host.E)
    (Q' : Matrix (Fin V.rank) (Fin b) D.host.E) (B : Fin k → Matrix (Fin W.rank) (Fin V.rank) D.host.E) (x : WO V W)
    (hxo : (Pᴴ * W.gram).map (incA D) * x * (V.gram⁻¹ * Qᴴ).map (incA D) = 0)
    (γ₀ : Matrix (Fin W.rank) (Fin V.rank) D.host.E) (c : Fin k → D.host.E) (y₁ : Matrix (Fin a) (Fin b) D.host.E)
    (hcy : γ₀ - W.gram⁻¹ * P'ᴴ * (Pᴴ * W.gram) * γ₀ * (V.gram⁻¹ * Qᴴ * (Q'ᴴ * V.gram)) = ∑ i, c i • B i + P * y₁ * Q) :
    symplO V W (x - GlobalTheory.IsoMean.emb V W P Q (P'.map (incA D) ⬝ x ⬝ Q'.map (incA D) : Mx D a b)) (γ₀.map (incA D)) =
      symplO V W x (GlobalTheory.IsoMean.cplx V W B ((Matrix.of fun (_ : Fin 1) i => c i).map (incA D))) := by
  rw [symplO_eq, symplO_eq, hO_sub_left, hO_proj, ← hO_sub_right]
  have e : γ₀.map (incA D) - ((W.gram⁻¹ * P'ᴴ * (Pᴴ * W.gram)).map (incA D) ⬝ γ₀.map (incA D) ⬝
      (V.gram⁻¹ * Qᴴ * (Q'ᴴ * V.gram)).map (incA D) : WO V W) =
      GlobalTheory.IsoMean.cplx V W B ((Matrix.of fun (_ : Fin 1) i => c i).map (incA D)) +
        GlobalTheory.IsoMean.emb V W P Q (y₁.map (incA D)) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub (incA D)), hcy, Matrix.map_add _ (map_add (incA D)),
      GlobalTheory.IsoMean.cplx_rat]
    simp only [Matrix.of_apply, GlobalTheory.IsoMean.emb, Matrix.map_mul]
  rw [e, hO_add_right, hO_emb_eq_zero V W P Q x hxo, add_zero]
