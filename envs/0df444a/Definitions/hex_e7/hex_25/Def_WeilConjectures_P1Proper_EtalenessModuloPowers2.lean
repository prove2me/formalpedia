-- Prove2me | Definitions.hex_e7.hex_25.Def_WeilConjectures_P1Proper_EtalenessModuloPowers2
-- name    : WeilConjectures_P1Proper_EtalenessModuloPowers2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:33.881194+00:00
-- url     : https://prove2.me/theorems/e7258e1a-ed20-5c1a-b8c2-43d22d83d8ab
-- title:
--   Étaleness from flatness and étaleness modulo all powers of an ideal
-- statement:
--   Let $B$ be noetherian, $C$ a finitely generated $B$-algebra, $J\subseteq B$ an ideal and $q$ a prime of $C$ containing $JC$. If $C/J^nC$ is flat and étale over $B/J^n$ for all $n$, then $C$ is étale over $B$ after inverting some element outside $q$ (`exists_etale_away_of_forall_flat_quotient`).
-- source:
--   Local flatness criterion (Matsumura, Commutative Ring Theory, Thm. 22.3); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime
import Theorems.hex_38.hex_22.Thm_WeilConjectures_P1Proper_flat_away_of_forall_flat_localization
import Mathlib
import Definitions.hex_96.hex_12.Def_WeilConjectures_P1Proper_FlatnessModuloPowers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étaleness from flatness and étaleness modulo all powers of an ideal -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false

universe u

section Main

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]

theorem exists_etale_away_of_forall_flat_quotient [IsNoetherianRing B] [Algebra.FiniteType B C]
    (J : Ideal B)
    (hflat : ∀ n : ℕ, Module.Flat (B ⧸ J ^ (n + 1)) (C ⧸ (J ^ (n + 1)).map (algebraMap B C)))
    (hunr : Algebra.FormallyUnramified (B ⧸ J) (C ⧸ J.map (algebraMap B C)))
    (q : Ideal C) [q.IsPrime] (hq : J.map (algebraMap B C) ≤ q) :
    ∃ s ∉ q, Algebra.Etale B (Localization.Away s) := by
  have hO : IsOpen (Algebra.unramifiedLocus B C ∩
      {Q : PrimeSpectrum C | Module.Flat B (Localization.AtPrime Q.asIdeal)}) :=
    Algebra.isOpen_unramifiedLocus.inter Module.Flat.isOpen_setOf_flat_localization_atPrime
  have hqO : (⟨q, ‹_›⟩ : PrimeSpectrum C) ∈ Algebra.unramifiedLocus B C ∩
      {Q : PrimeSpectrum C | Module.Flat B (Localization.AtPrime Q.asIdeal)} :=
    ⟨mem_unramifiedLocus_of_formallyUnramified_quotient J hunr ⟨q, ‹_›⟩ hq,
      flat_localization_of_forall_flat_quotient J hflat q hq⟩
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hqs, hs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hqO hO
  have hu : Algebra.FormallyUnramified B (Localization.Away s) :=
    Algebra.basicOpen_subset_unramifiedLocus_iff.mp fun x hx => (hs hx).1
  have hf : Module.Flat B (Localization.Away s) :=
    flat_away_of_forall_flat_localization s fun Q hQ => (hs (show Q ∈ PrimeSpectrum.basicOpen s
      from hQ)).2
  have : Algebra.FinitePresentation B C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FinitePresentation C (Localization.Away s) :=
    IsLocalization.Away.finitePresentation s
  have : Algebra.FinitePresentation B (Localization.Away s) :=
    Algebra.FinitePresentation.trans B C _
  exact ⟨s, hqs, Algebra.Etale.of_formallyUnramified_of_flat⟩

end Main

end WeilConjectures.P1Proper


