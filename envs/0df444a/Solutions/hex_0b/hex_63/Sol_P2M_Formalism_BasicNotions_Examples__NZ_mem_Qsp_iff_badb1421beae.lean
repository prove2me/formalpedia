-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_mem_Qsp_iff_badb1421beae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:29:28.268815+00:00
-- url     : https://prove2.me/submissions/211cfa52-57d2-45a0-a56a-038ba5354fe4

import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)
variable {μ : D.what₂.Tup} (s : EE →ₗ[ℂ] S.Amb μ) (hs : ∀ y, S.iota μ (s y) = y)
  (hV : ∀ y, s y ∈ S.V0 μ) (hU : ∀ y, ∀ u ∈ S.Usp μ, inner ℂ u (s y) = 0)
  (hiso : ∀ y z, inner ℂ (s y) (s z) = inner ℂ y z)
include hs hV hU
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (x : S.Amb μ) : x ∈ S.Qsp μ ↔ x = s (S.iota μ x) := by
  have hsQ : ∀ y, s y ∈ S.Qsp μ := fun y => ⟨hV y, (Submodule.mem_orthogonal _ _).mpr (hU y)⟩
  constructor
  · intro hx
    have h1 : x - s (S.iota μ x) ∈ S.Usp μ :=
      ⟨Submodule.sub_mem _ hx.1 (hV _),
        (show S.iota μ (x - s (S.iota μ x)) = 0 by rw [map_sub, hs, sub_self])⟩
    have h2 : x - s (S.iota μ x) ∈ (S.Usp μ)ᗮ := Submodule.sub_mem _ hx.2 (hsQ _).2
    have h3 := Submodule.inner_right_of_mem_orthogonal h1 h2
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h3)
  · intro hx
    rw [hx]; exact hsQ _
end Formalism.BasicNotions.Examples₂.NZ
