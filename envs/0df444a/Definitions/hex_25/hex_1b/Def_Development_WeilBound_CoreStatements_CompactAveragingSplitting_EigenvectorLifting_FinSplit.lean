-- Prove2me | Definitions.hex_25.hex_1b.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_FinSplit
-- name    : Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_FinSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:03:56.462689+00:00
-- url     : https://prove2.me/theorems/251b4bd2-e841-523b-a634-6b5c845845ff
-- title:
--   Fin Split
-- statement:
--   Definitions and structural lemmas for Fin Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/FinSplit.lean

import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThK
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
structure IsFinAt (B : Base F E) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : FinMaps F a a') (v : Pl F) : Prop where
  onto : (SB _).map (R.p v) = ⊤
  onto' : (SB _).map (R.p' v) = ⊤
  inv : augAt om v ≤ LinearMap.ker (R.p v)
  inv' : augAt om' v ≤ LinearMap.ker (R.p' v)
  equiv : ∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∀ φ' ∈ SB _, ∀ φ₁ ∈ SB _, ∀ φ₁' ∈ SB _,
    Acts (evFin F v) (om (1, h)) φ φ₁ → Acts (evFin F v) (om' (1, h)) φ' φ₁' →
    R.p v φ = R.p' v φ' → R.p v φ₁ = R.p' v φ₁'
  nontriv : Nontrivial (R.Pi v)
  irred : ∀ N : Submodule ℂ (R.Pi v), (∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∀ φ₁ ∈ SB _,
    Acts (evFin F v) (om (1, h)) φ φ₁ → R.p v φ ∈ N → R.p v φ₁ ∈ N) → N = ⊥ ∨ N = ⊤
  sph : v ∉ X.T → R.p v (G.M.vac v) = R.p' v (G.M'.vac v) ∧ R.p v (G.M.vac v) ≠ 0
  zeta : ∀ hv : v ∈ B.P, v ∈ X.T → IsZetaAt B G X R ⟨v, hv⟩
def FinAt (Q : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], Chars F E → Pl F → Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) om om', IsTriple B G X om om' → ∀ v, Q F E X v →
      ∃ R, IsFinAt B G X om om' R v
def FinRam : Prop := FinAt fun _ _ _ _ _ _ _ X v => v ∈ X.T
def FinSplit : Prop := FinAt fun F E _ _ _ _ _ X v => v ∉ X.T ∧ Nonempty (E →ₐ[F] Fv F v)
def FinInert : Prop := FinAt fun F E _ _ _ _ _ X v => v ∉ X.T ∧ IsEmpty (E →ₐ[F] Fv F v)
end PositivityTheory.ThK


