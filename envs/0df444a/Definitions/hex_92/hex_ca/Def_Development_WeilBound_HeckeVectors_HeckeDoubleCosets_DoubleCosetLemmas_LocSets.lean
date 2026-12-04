-- Prove2me | Definitions.hex_92.hex_ca.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets
-- name    : Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:53:01.738448+00:00
-- url     : https://prove2.me/theorems/92cafcbc-e316-50fb-82ac-b8f6d4fa939e
-- title:
--   Loc Sets
-- statement:
--   Definitions and structural lemmas for Loc Sets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocSets.lean

import Definitions.hex_c7.hex_1b.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocBox
import Definitions.hex_bb.hex_35.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocCount
import Definitions.hex_03.hex_df.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
def UnM {n : ℕ} (x : Matrix (Fin n) (Fin n) (Cv v)) : Prop := IntM x ∧ Valued.v x.det = 1
def ParM {r c : ℕ} (x : Matrix (Fin (r + c)) (Fin (r + c)) (Cv v)) : Prop :=
  UnM (bAA x) ∧ SmM (bDA x) ∧ IntM (bAD x) ∧ UnM (bDD x)
section Clopen
variable {X : Type} [TopologicalSpace X] {a b : ℕ} {ϖ : Cv v}
end Clopen
variable [MeasurableSpace (Cv v)] [BorelSpace (Cv v)] {μ : Measure (Cv v)}
section Sum
variable {n : ℕ} {H : Subgroup (GL (Fin n) (Cv v))} {Q : Matrix (Fin n) (Fin n) (Cv v) → Prop}
  (hQ : ∀ k, k ∈ H ↔ Q k.1) (hU : ∀ x, Q x → UnM x) (g : GL (Fin n) (Cv v))
include hQ hU
variable (h : Pack μ) (hc : IsClopen {x | Q x})
include h hc
variable {F : GL (Fin n) (Cv v) → ℂ} (hR : ∀ z, ∀ k ∈ H, F (z * k) = F z)
  (h0 : ∀ z, z ∉ DoubleCoset.doubleCoset g (H : Set _) H → F z = 0)
  {P : Matrix (Fin n) (Fin n) (Cv v) → Prop} {y : ℂ}
include hR h0
end Sum
end CompanionTheory.D.Upq.DoubleCosetLemmas


