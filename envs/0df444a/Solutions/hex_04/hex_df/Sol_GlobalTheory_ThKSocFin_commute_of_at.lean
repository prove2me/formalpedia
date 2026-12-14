-- Prove2me | solution 1 for GlobalTheory.ThKSocFin.commute_of_at
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:54:31.359807+00:00
-- url     : https://prove2.me/submissions/7f1eca73-41f6-4937-9661-180e0fc89658

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_6a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleArchimedeanComponents
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_fd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingGlobal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKSocFin
open GlobalTheory.ThKLocSS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : ℕ} {W : Spc F E d}

theorem solution {v w : Pl F} (hvw : w ≠ v) {h h' : UA σ W.J} (hh : h ∈ UAt σ W (evFin F w))
    (hh' : h' ∈ UAt σ W (evFin F v)) : h * h' = h' * h := by
  classical
  have hev : ∀ a b : Pl F, a ≠ b →
      GlobalTheory.AdelicU.evFin F a (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.pairA F 0
        (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.singleV F b 1)) = 0 ∧
      GlobalTheory.AdelicU.evFin F b (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.pairA F 0
        (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.singleV F b 1)) = 1 := by
    intro a b hab
    constructor
    · show (RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) b
        (1 : b.adicCompletion F)) a = 0
      exact RestrictedProduct.single_eq_of_ne (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F)
        (1 : b.adicCompletion F) hab
    · show (RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) b
        (1 : b.adicCompletion F)) b = 1
      exact RestrictedProduct.single_eq_same (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) b
        (1 : b.adicCompletion F)
  obtain ⟨he1, he2⟩ := hev w v hvw
  obtain ⟨hf1, hf2⟩ := hev v w (Ne.symm hvw)
  set e : AdeleRing (𝓞 F) F := Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.pairA F 0
    (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.singleV F v 1) with he_def
  set f : AdeleRing (𝓞 F) F := Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.pairA F 0
    (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.singleV F w 1) with hf_def
  set A := GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat h - 1 with hA_def
  set B := GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat h' - 1 with hB_def
  have hA : e • A = 0 := hh e he1
  have hA' : (1 - f) • A = 0 := hh (1 - f) (by rw [map_sub, map_one, hf2, sub_self])
  have hB : f • B = 0 := hh' f hf1
  have hB' : (1 - e) • B = 0 := hh' (1 - e) (by rw [map_sub, map_one, he2, sub_self])
  have hB2 : B = e • B := by
    rw [sub_smul, one_smul, sub_eq_zero] at hB'
    exact hB'
  have hA2 : A = f • A := by
    rw [sub_smul, one_smul, sub_eq_zero] at hA'
    exact hA'
  have hAB : A * B = 0 := by
    rw [hB2, Matrix.mul_smul, ← Matrix.smul_mul, hA, Matrix.zero_mul]
  have hBA : B * A = 0 := by
    rw [hA2, Matrix.mul_smul, ← Matrix.smul_mul, hB, Matrix.zero_mul]
  have key : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat (h * h') =
      GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat (h' * h) := by
    show GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat h *
        GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat h' =
      GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat h' *
        GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat h
    have e1 : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat h *
        GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat h' = 1 + A + B + A * B := by
      rw [hA_def, hB_def]; noncomm_ring
    have e2 : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat h' *
        GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat h = 1 + A + B + B * A := by
      rw [hA_def, hB_def]; noncomm_ring
    rw [e1, e2, hAB, hBA]
  exact Subtype.ext (Units.ext key)
