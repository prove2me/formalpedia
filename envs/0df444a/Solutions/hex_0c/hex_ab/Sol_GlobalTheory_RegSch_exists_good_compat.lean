-- Prove2me | solution 1 for GlobalTheory.RegSch.exists_good_compat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:55:04.031557+00:00
-- url     : https://prove2.me/submissions/c55626e9-9c21-43a3-b10f-eb0a023944ca

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_b9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGoodCompatThree
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_89.hex_b2.Thm_GlobalTheory_MixModel_HypDec_sum_eq_one_rat
import Theorems.hex_1e.hex_36.Thm_GlobalTheory_MixModel_gram_conjTranspose
import Theorems.hex_9b.hex_f7.Thm_GlobalTheory_RegSch_StdPos_exists_adelic_frame_std
import Theorems.hex_79.hex_0c.Thm_GlobalTheory_RegSch_StdPos_exists_lattice_std
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG
section Embedding
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E)
end Embedding
end GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
end
end
section
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG
section Embedding
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E)
end Embedding
end GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
end
end
section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable (a : GL (Fin V.rank) (AE D))
end Record
end GlobalTheory.Doubling
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch
open Formalism.UG (cT bc cT_mul cT_one)
open Matrix StdPos
theorem solution : ∀ (D : D7) (T T' : HSp D) (t : ℕ) (d : HypDec T T' t) (l' : GlobalTheory.RegSch.Lvl T'), l'.Good →
    ∃ l : GlobalTheory.RegSch.Lvl T, l.Good ∧ GlobalTheory.RegSch.Compat d l l' := by
  intro D T T' t d l' hl'
  have sw : ∀ {k l : ℕ} {A : Matrix (Fin T.rank) (Fin k) D.host.E} {B : Matrix (Fin T.rank) (Fin l) D.host.E}
      {C : Matrix (Fin k) (Fin l) D.host.E}, Aᴴ * T.gram * B = C → Bᴴ * T.gram * A = Cᴴ := fun h => by
    rw [← h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, gram_conjTranspose, Matrix.mul_assoc]
  have XY := (sw d.e'e).trans conjTranspose_one
  have XI := (sw d.i₀e).trans conjTranspose_zero
  have YI := (sw d.i₀e').trans conjTranspose_zero
  have h0 := isHermND_gram T'
  have hu : IsUnit T'.gram.det := h0.2.isUnit
  have QX : d.q0 * d.e = 0 := by rw [HypDec.q0, Matrix.mul_assoc, d.i₀e, Matrix.mul_zero]
  have QY : d.q0 * d.e' = 0 := by rw [HypDec.q0, Matrix.mul_assoc, d.i₀e', Matrix.mul_zero]
  have QI : d.q0 * d.i₀ = 1 := by rw [HypDec.q0, Matrix.mul_assoc, d.iso, nonsing_inv_mul _ hu]
  obtain ⟨L, hL, hd, hs⟩ := exists_lattice_std D.sp.cm.sig T.gram (isHermND_gram T).2 h0.2 hl'.1 hl'.2.1
    (X := d.e) (Y := d.e') (I := d.i₀) (Q := d.q0) d.ee d.e'e' d.e'e XY XI YI QX QY QI
    (mul_nonsing_inv_cancel_left _ _ hu) d.sum_eq_one_rat
  have := (isCMExt_host D).1
  obtain ⟨a, ha, hf⟩ := exists_adelic_frame_std D.sp.cm.sig T.gram d.rank_add (X := d.e) (Y := d.e') (I := d.i₀)
    (Q := d.q0) d.ee d.e'e' d.e'e XY d.i₀e d.i₀e' XI YI d.iso QX QY QI l'.c hl'.2.2 (P := d.pX) (P' := d.pY) (Q' := d.p0)
    rfl rfl rfl
  exact ⟨⟨L, a⟩, ⟨hL, hd, ha⟩, hs, hf⟩
