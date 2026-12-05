-- Prove2me | Definitions.hex_93.hex_e1.Def_WeilConjectures_P1Proper_StrictDescentLevelHeavy1
-- name    : WeilConjectures_P1Proper_StrictDescentLevelHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:12:01.299751+00:00
-- url     : https://prove2.me/theorems/93e1696c-0995-5e83-9dd4-f291c4178b28
-- title:
--   Maps between henselized local rings of neighbourhoods
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An affine étale neighbourhood of $\bar s$ (Lean `ANbhd s`) is an étale $A$-algebra $R$ with $\psi:R\to\Omega$ compatible with $\bar s$; $\mathfrak q=\ker\psi$, $B=R_{\mathfrak q}$, and $B^h$ is the henselization of $(B,\mathfrak m_B)$. The file proves that a map from $B^h$ to a local ring is local as soon as $\mathfrak m_B$ maps into the maximal ideal, registers that `toOShh` is local, and introduces `hMap`: $B^h\to B_2^h$ induced by a morphism of neighbourhoods.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization
import Definitions.hex_b7.hex_a5.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy3
import Definitions.hex_e1.hex_3a.Def_WeilConjectures_P1Proper_StrictDescentLevel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Maps between henselized local rings of neighbourhoods -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.StrictDescent

open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox WeilConjectures.P1Proper.ApproxE6

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of A))

attribute [instance] ANbhd.etale

namespace ANbhd

variable {s} (N : ANbhd s)

lemma isLocalHom_of_Bh {T : Type} [CommRing T] [IsLocalRing T] (f : N.Bh →+* T)
    (hf : (maximalIdeal N.B).map (f.comp (algebraMap N.B N.Bh)) ≤ maximalIdeal T) :
    IsLocalHom f := by
  refine ((local_hom_TFAE f).out 0 2).mpr ?_
  rw [WeilConjectures.ArtinApprox.maximalIdeal_pairHenselization, Ideal.map_map]
  exact hf

/-- `B^h → O^sh` is local. Registered as an instance. -/
instance isLocalHom_toOShh : IsLocalHom N.toOShh.toRingHom :=
  N.isLocalHom_of_Bh _ (by rw [toOShh_comp]; exact N.map_maximalIdeal_le)

variable {N} {N₂ : ANbhd s}

lemma map_le_Bh₂ (b : Hom N₂ N) :
    letI := algBh₂ b
    (maximalIdeal N.B).map (algebraMap N.B N₂.Bh) ≤ maximalIdeal N₂.Bh := by
  letI := algBh₂ b
  haveI : IsLocalHom ((algebraMap N₂.B N₂.Bh).comp (locMap b)) := by
    haveI : IsLocalHom (algebraMap N₂.B N₂.Bh) := by
      refine ((local_hom_TFAE _).out 0 2).mpr ?_
      rw [WeilConjectures.ArtinApprox.maximalIdeal_pairHenselization]
    infer_instance
  exact ((local_hom_TFAE (algebraMap N.B N₂.Bh)).out 0 2).mp ‹_›

/-- The map of henselizations induced by a morphism of neighbourhoods. -/
def hMap (b : Hom N₂ N) : N.Bh →+* N₂.Bh :=
  letI := algBh₂ b
  (pairHenselizationLift (map_le_Bh₂ b)).toRingHom

lemma hMap_algebraMap (b : Hom N₂ N) (x : N.B) :
    hMap b (algebraMap N.B N.Bh x) = algebraMap N₂.B N₂.Bh (locMap b x) := by
  letI := algBh₂ b
  exact (pairHenselizationLift (map_le_Bh₂ b)).commutes x

variable (N) (K : Type) [Field K] [Algebra K A]

variable [Algebra.FiniteType K A]

end ANbhd

end WeilConjectures.P1Proper.StrictDescent


