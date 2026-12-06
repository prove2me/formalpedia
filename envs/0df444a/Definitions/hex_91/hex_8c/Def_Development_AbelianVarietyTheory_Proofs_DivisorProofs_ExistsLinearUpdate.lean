-- Prove2me | Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:38:45.09568+00:00
-- url     : https://prove2.me/theorems/918c7cfb-0afd-5df9-ab57-f8f1dafcbc28
-- title:
--   Exists Linear Update
-- statement:
--   Definitions and structural lemmas for Exists Linear Update, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearUpdate.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SoPure
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def atOp (v : Pl F) (π : ((κ → Fv F v) → ℂ) →ₗ[ℂ] ((κ → Fv F v) → ℂ)) : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ) where
  toFun Φ x := π (fun y => Φ (x + fun i => GlobalTheory.LatVac.liftV v (y i - evFin F v (x i)))) (fun i => evFin F v (x i))
  map_add' Φ Ψ := by
    funext x
    have e : (fun y : κ → Fv F v => (Φ + Ψ) (x + fun i => GlobalTheory.LatVac.liftV v (y i - evFin F v (x i)))) =
      (fun y => Φ (x + fun i => GlobalTheory.LatVac.liftV v (y i - evFin F v (x i)))) +
        (fun y => Ψ (x + fun i => GlobalTheory.LatVac.liftV v (y i - evFin F v (x i)))) := rfl
    rw [e, map_add, Pi.add_apply, Pi.add_apply]
  map_smul' c Φ := by
    funext x
    have e : (fun y : κ → Fv F v => (c • Φ) (x + fun i => GlobalTheory.LatVac.liftV v (y i - evFin F v (x i)))) =
      c • (fun y => Φ (x + fun i => GlobalTheory.LatVac.liftV v (y i - evFin F v (x i)))) := rfl
    rw [e, map_smul, Pi.smul_apply, Pi.smul_apply, RingHom.id_apply]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
end GlobalTheory.SoPure
end


