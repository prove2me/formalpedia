-- Prove2me | Definitions.hex_e4.hex_81.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HoweMaximalTori_MaxSplit
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HoweMaximalTori_MaxSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:42:44.191963+00:00
-- url     : https://prove2.me/theorems/e4813d75-83cb-5de8-861d-9a06c0094f6c
-- title:
--   Max Split
-- statement:
--   Definitions and structural lemmas for Max Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/HoweMaximalTori/MaxSplit.lean

import Definitions.hex_4f.hex_77.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_CompDef
import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HoweDualityUnitaryAlt
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
def KSSub : Prop := AllLocal fun k _ _ _ _ _ K _ _ _ c ψ =>
  ∀ (m n : ℕ) (κ : Type) [Fintype κ] (JA : Matrix (Fin m) (Fin m) K) (N : ℕ) (JB : Matrix (Fin N) (Fin N) K)
    (d : Darboux (symp (R := k) c (-1) JA JB) κ) (χ : Kˣ →* Circle) (Cy : Matrix (Fin N) (Fin n) K) omA omB l, Continuous χ →
    n < m → m < 2 * n → IsSplitPair c ψ JA JB d χ Cy omA omB l →
    ∃ K₀ : Submodule ℂ (UG c JB → ℂ), K₀ ≤ (SB (κ → k)).map (secOf omB l) ∧ K₀ ≠ ⊥ ∧
      (∀ S : Submodule ℂ (UG c JB → ℂ), S ≤ (SB (κ → k)).map (secOf omB l) → (∀ f ∈ S, ∀ h, (fun g => f (g * h)) ∈ S) →
        S ≠ ⊥ → K₀ ≤ S) ∧
      ∀ S : Submodule ℂ (UG c JB → ℂ), K₀ ≤ S → S ≤ (SB (κ → k)).map (secOf omB l) → (∀ f ∈ S, ∀ h, (fun g => f (g * h)) ∈ S) →
        S = K₀ ∨ S = (SB (κ → k)).map (secOf omB l)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def MaxAt {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (om : Rep σ X W) (v : Pl F) : Prop :=
  ∀ N N', Maximal (fun P => GlobalTheory.Published.ThetaSub om v P ∧ P ≠ SB _) N → Maximal (fun P => GlobalTheory.Published.ThetaSub om v P ∧ P ≠ SB _) N' →
    N = N'
def MaxOn (Q : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], Chars F E → Pl F → Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ v, Q F E X v →
      MaxAt om v ∧ MaxAt om' v
def MaxFinT : Prop := MaxOn fun _ _ _ _ _ _ _ _ _ => True
def MaxInert : Prop := MaxOn fun F E _ _ _ _ _ _ v => IsEmpty (E →ₐ[F] Fv F v)
def MaxSplit : Prop := MaxOn fun F E _ _ _ _ _ _ v => Nonempty (E →ₐ[F] Fv F v)
end PositivityTheory.HoweDualityUnitaryAlt
end


