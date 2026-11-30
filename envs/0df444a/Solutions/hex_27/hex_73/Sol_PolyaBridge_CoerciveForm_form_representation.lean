-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.form_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:35.242892+00:00
-- url     : https://prove2.me/submissions/01d64c8d-5a77-4dbf-9911-a31d79cd0e35

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f8.hex_c8.Thm_PolyaBridge_InverseOperator_inverse_apply
public import Theorems.hex_c2.hex_3a.Thm_PolyaBridge_CoerciveForm_form_equation_iff
public import Theorems.hex_77.hex_cd.Thm_PolyaBridge_CoerciveForm_formInverse_injective

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoerciveForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.CoerciveForm
theorem _root_.solution (J : V →L[ℝ] H) (hJdense : DenseRange J)
    (hJinj : Function.Injective J) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (u : V) (f : H) :
    (∃ hu : J u ∈ (associatedOperator J B hB).domain,
      associatedOperator J B hB ⟨J u, hu⟩ = f) ↔
      ∀ v : V, B u v = ⟪f, J v⟫_ℝ := by
  rw [form_equation_iff]
  constructor
  · rintro ⟨hu, huf⟩
    have hJu := InverseOperator.inverse_apply (formInverse J B hB)
      (formInverse_injective J hJdense B hB) ⟨J u, hu⟩
    change formInverse J B hB (associatedOperator J B hB ⟨J u, hu⟩) = J u at hJu
    rw [huf] at hJu
    exact hJinj hJu.symm
  · intro hu
    have hJu : J u = formInverse J B hB f := by rw [hu]; rfl
    have hm : J u ∈ (associatedOperator J B hB).domain := by
      rw [associatedOperator, InverseOperator.domain]
      exact ⟨f, hJu.symm⟩
    refine ⟨hm, ?_⟩
    have hv : (⟨J u, hm⟩ : (associatedOperator J B hB).domain) =
        InverseOperator.domainVector (formInverse J B hB) f := Subtype.ext hJu
    rw [hv]
    exact InverseOperator.apply_vector (formInverse J B hB)
      (formInverse_injective J hJdense B hB) f
end PolyaBridge.CoerciveForm
