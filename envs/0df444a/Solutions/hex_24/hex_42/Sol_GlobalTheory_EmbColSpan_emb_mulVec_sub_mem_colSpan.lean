-- Prove2me | solution 1 for GlobalTheory.EmbColSpan.emb_mulVec_sub_mem_colSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:58:06.385121+00:00
-- url     : https://prove2.me/submissions/816433b0-6c98-4d43-8d19-273801db5dca

import Mathlib
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_32.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixActionColumnSpan
import Theorems.hex_c1.hex_f0.Thm_GlobalTheory_EmbColSpan_single_mem_colSpan
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_Supp_adTens_ext
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AdelicU_Supp_compFin_one_tmul
import Theorems.hex_79.hex_86.Thm_GlobalTheory_AdelicU_Supp_compFin_singleTens_ne
import Theorems.hex_29.hex_28.Thm_GlobalTheory_AdelicU_Supp_compFin_singleTens_self
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_AdelicU_Supp_compInf_singleTens
import Theorems.hex_91.hex_70.Thm_GlobalTheory_AdelicU_Supp_singleTens_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AdelicU.Supp.compFin_singleTens_self
attribute [local simp] GlobalTheory.AdelicU.Supp.compInf_singleTens
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.EmbColSpan
open GlobalTheory.AdelicU.Supp (singleTens compFin_singleTens_self compFin_singleTens_ne compInf_singleTens singleTens_mul
  compFin_one_tmul adTens_ext)
namespace GlobalTheory.EmbColSpan
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X : Matrix (Fin n) (Fin r) E)
    (v : HeightOneSpectrum (𝓞 F)) (x : GLoc σ J v) (z : Fin n → AF F ⊗[F] E) (I : Set (Fin r)),
    (matHom _ σ J x).1 *ᵥ (fun a => compFin F E v (z a)) - (fun a => compFin F E v (z a)) ∈
      Submodule.span (Fv F v ⊗[F] E) ((fun l a => inclR (F := F) (Fv F v) (X a l)) '' I) →
    (matHom _ σ J (emb σ J v x)).1 *ᵥ z - z ∈ GlobalTheory.StdPar.colSpan F X I := by
  intro F E _ _ _ _ _ σ n J r X v x z I h
  have key := single_mem_colSpan X v I _ h
  have hf : ∀ (u : HeightOneSpectrum (𝓞 F)) (g : GAd σ J) (a : Fin n),
      compFin F E u (((matHom _ σ J g).1 *ᵥ z) a) =
        ((matHom _ σ J (proj σ J u g)).1 *ᵥ fun b => compFin F E u (z b)) a := fun u g a =>
    RingHom.map_mulVec (compFin F E u) _ z a
  have hi : ∀ (w : InfinitePlace F) (g : GAd σ J) (a : Fin n),
      compInf F E w (((matHom _ σ J g).1 *ᵥ z) a) =
        ((matHom _ σ J (projArch σ J w g)).1 *ᵥ fun b => compInf F E w (z b)) a := fun w g a =>
    RingHom.map_mulVec (compInf F E w) _ z a
  convert key using 1
  funext a
  refine adTens_ext (fun w => ?_) fun u => ?_
  · rw [compInf_singleTens, Pi.sub_apply, map_sub, hi, projArch_emb, map_one, Units.val_one, one_mulVec, sub_self]
  · by_cases e : u = v
    · subst e
      rw [compFin_singleTens_self, Pi.sub_apply, map_sub, hf, proj_emb_self, Pi.sub_apply]
    · rw [compFin_singleTens_ne e, Pi.sub_apply, map_sub, hf, proj_emb_ne σ J e, map_one, Units.val_one, one_mulVec,
        sub_self]
end GlobalTheory.EmbColSpan
