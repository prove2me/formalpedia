-- Prove2me | Definitions.hex_9d.hex_9f.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCG
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCG
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:22:31.004453+00:00
-- url     : https://prove2.me/theorems/9d9f1324-db81-5af3-9cf7-1c488d781511
-- title:
--   Theta CG
-- statement:
--   Definitions and structural lemmas for Theta CG, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCG.lean

import Definitions.hex_3d.hex_7b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCS
import Definitions.hex_f4.hex_7c.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
namespace Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def GelfAd (D : D7) : Prop := ∀ (V : HSp D) (τ : D.what₂.Tau) (n : ℕ), ∀ k ∈ GinfC V, ∀ f : GA D V → ℂ, Smo (th0 D) V f →
  gelf (th0 D) V τ n (rTr V k f) = rTr V k (gelf (th0 D) V τ n f)
def ZFin {D : D7} (V : HSp D) (φ : GA D V → ℂ) : Prop :=
  ∃ W : Submodule ℂ (GA D V → ℂ), FiniteDimensional ℂ W ∧ φ ∈ W ∧ ∀ τ k, ∀ f ∈ W, gelf (th0 D) V τ k f ∈ W
def ZFinConj (D : D7) : Prop := ∀ (V : HSp D) (φ : GA D V → ℂ), Smo (th0 D) V φ → ZFin V φ → ZFin V (star φ)
variable {D : D7} {V : HSp D}
def adI (k : GA D V) (τ : D.what₂.Tau) (X : Matrix (Fin V.rank) (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ :=
  infMat D.sp.cm.sig V.gram (th0 D τ) k⁻¹ * X * infMat D.sp.cm.sig V.gram (th0 D τ) k
def CoCpt (N : Subgroup (GA D V)) : Prop :=
  ∃ K : Set N, IsCompact K ∧ ∀ n : N, ∃ γ : (GQ V).subgroupOf N, γ • n ∈ K
def NICpt (D : D7) : Prop := ∀ (V : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E), IsIsoFrame V C → CoCpt (NI V C)
end Formalism.L2.Fam.ThC
end


