-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3.N_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:51:03.837141+00:00
-- url     : https://prove2.me/submissions/9bc1707c-ef8e-4a12-8821-8612af1a55dd

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_7a.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceEmbedding
import Theorems.hex_41.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_fv_mem
import Theorems.hex_6e.hex_d9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_N_Fsp
import Theorems.hex_27.hex_be.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open PI.UnitaryGroupMassFormula.GsFr PI.UnitaryGroupMassFormula.DLm.Gram
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {n : B.Mat k r} (hn : n ∈ Nset k r)
    {p : Fin (2 * r + k + 1) → ℂ} (hp : ∀ b, herm (Hpk k r) p (fvec k r z b) = 0) (a : Fin (r + 1)) :
    herm (Hpk k r) (n *ᵥ p) (fvec k r z a) = 0 := by
  have hdet : IsUnit n.det := by
    by_contra hnd
    have h0 : n⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit n hnd
    have hm := (Formalism.QuantumDeterminants.WeylGroupFacts.mem_n_inv hn).1
    rw [h0] at hm
    have hm' : (0 : B.Mat k r)ᴴ * Hpk k r * 0 = Hpk k r := hm
    rw [Matrix.mul_zero] at hm'
    have := congrFun (congrFun hm' ⟨r + k, by omega⟩) ⟨r + k, by omega⟩
    simp [Hpk] at this
  have hinv : n * n⁻¹ = 1 := Matrix.mul_nonsing_inv n hdet
  have hU : ∀ x y, herm (Hpk k r) (n *ᵥ x) (n *ᵥ y) = herm (Hpk k r) x y := by
    intro x y
    have hh' : nᴴ * Hpk k r * n = Hpk k r := hn.1
    show star (n *ᵥ y) ⬝ᵥ (Hpk k r *ᵥ (n *ᵥ x)) = star y ⬝ᵥ (Hpk k r *ᵥ x)
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hh']
  have horthF : ∀ g ∈ Fsp k r z, herm (Hpk k r) p g = 0 := by
    intro g hg
    refine Submodule.span_induction (p := fun g _ => herm (Hpk k r) p g = 0) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨b, rfl⟩
      exact hp b
    · show star (0 : Fin (2 * r + k + 1) → ℂ) ⬝ᵥ (Hpk k r *ᵥ p) = 0
      simp
    · intro x y _ _ hx hy
      have hx' : star x ⬝ᵥ (Hpk k r *ᵥ p) = 0 := hx
      have hy' : star y ⬝ᵥ (Hpk k r *ᵥ p) = 0 := hy
      show star (x + y) ⬝ᵥ (Hpk k r *ᵥ p) = 0
      rw [star_add, add_dotProduct, hx', hy', add_zero]
    · intro c x _ hx
      have hx' : star x ⬝ᵥ (Hpk k r *ᵥ p) = 0 := hx
      show star (c • x) ⬝ᵥ (Hpk k r *ᵥ p) = 0
      rw [star_smul, smul_dotProduct, hx', smul_zero]
  have hf : n⁻¹ *ᵥ fvec k r z a ∈ Fsp k r z := N_Fsp hz (Formalism.QuantumDeterminants.WeylGroupFacts.mem_n_inv hn) (fv_mem z a)
  calc herm (Hpk k r) (n *ᵥ p) (fvec k r z a)
      = herm (Hpk k r) (n *ᵥ p) (n *ᵥ (n⁻¹ *ᵥ fvec k r z a)) := by
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    _ = herm (Hpk k r) p (n⁻¹ *ᵥ fvec k r z a) := hU _ _
    _ = 0 := horthF _ hf
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
