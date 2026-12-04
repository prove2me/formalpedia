-- Prove2me | Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T07:35:56.321622+00:00
-- url     : https://prove2.me/theorems/c7de32be-12e8-53d7-9fc5-380eedf025fc
-- title:
--   Bessel Character Generic Character Laws
-- statement:
--   Definitions and structural lemmas for Bessel Character Generic Character Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselCharacterGenericCharacterLaws.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.BesselChar
section Alg
variable {R : Type} [CommRing R] {n ρ : ℕ}
def StrictUp (T : Matrix (Fin ρ) (Fin ρ) R) : Prop := ∀ j i, i ≤ j → T j i = 0
def Unip (E : Matrix (Fin n) (Fin ρ) R) (K : Matrix (Fin ρ) (Fin n) R) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∃ T : Matrix (Fin ρ) (Fin ρ) R, StrictUp T ∧ M * E = E + E * T) ∧ ∀ y, K *ᵥ y = 0 → ∃ a, M *ᵥ y = y + E *ᵥ a
def superSum (c : Fin ρ → R) (T : Matrix (Fin ρ) (Fin ρ) R) (b : Fin ρ → R) : R :=
  (∑ i : Fin ρ, ∑ j : Fin ρ, if j.1 = i.1 + 1 then c i * T i j else 0) +
    ∑ i : Fin ρ, if i.1 + 1 = ρ then c i * b i else 0
def coordSum (c : Fin ρ → R) (L : Matrix (Fin ρ) (Fin n) R) (E : Matrix (Fin n) (Fin ρ) R) (z : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) : R :=
  superSum c (L * (M - 1) * E) ((L * (M - 1)) *ᵥ z)
end Alg
section Adelic
variable {D : D7}
local infixl:70 " *ₘ " => HMul.hMul
abbrev perpMat (B : HSp D) {ρ : ℕ} (e : Matrix (Fin B.rank) (Fin ρ) D.host.E) : Matrix (Fin ρ) (Fin B.rank) D.host.E :=
  Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) e * B.gram
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
end Adelic
end GlobalTheory.BesselChar
end


