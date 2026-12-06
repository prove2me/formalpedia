-- Prove2me | solution 1 for GlobalTheory.St.G.ColLevel.third_fwd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:10:47.441781+00:00
-- url     : https://prove2.me/submissions/33121acd-7086-459d-9066-f015f41b3d28

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumnsStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel
import Theorems.hex_87.hex_ca.Thm_GlobalTheory_St_G_ColLevel_act_frame
import Theorems.hex_69.hex_29.Thm_GlobalTheory_St_G_ColLevel_conj_act
import Theorems.hex_dc.hex_0a.Thm_GlobalTheory_St_G_ColLevel_embA_nat
import Theorems.hex_a9.hex_b4.Thm_GlobalTheory_St_G_ColLevel_inModL_add
import Theorems.hex_5f.hex_91.Thm_GlobalTheory_St_G_ColLevel_inModL_coprime
import Theorems.hex_16.hex_fb.Thm_GlobalTheory_St_G_ColLevel_inModL_of_mul
import Theorems.hex_d7.hex_9c.Thm_GlobalTheory_St_G_ColLevel_proj_lift
import Theorems.hex_d9.hex_87.Thm_GlobalTheory_St_G_ColLevel_proj_span
import Theorems.hex_f3.hex_39.Thm_GlobalTheory_St_G_ColLevel_sub_mulVec_in
import Theorems.hex_b6.hex_d3.Thm_P2M_GlobalTheory_St_G_ColLevel_embA_add__9ad1a36d8ec4
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.ColLevel
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
variable {X u wt ιA}
theorem solution (hι : IsAdeleIso X ιA) {Fr : FrQ D wt} (hL : FrLink X u wt ιA Fr)
    (hΛ : ∀ x, x ∈ hat D.host.F (Mq wt) ↔ embA X wt ιA x ∈ X.B.I.Lf)
    (hinj : Function.Injective (embA X wt ιA))
    {c : ℕ} (hcop : Nat.Coprime c X.B.g)
    {p : VA X.B.I →ₗ[X.B.I.E ⊗[X.B.I.F] Af X.B.I.F] VA X.B.I}
    (himg : ∀ y, ∃ x, p y = embA X wt ιA x)
    (hfix : ∀ x, p (embA X wt ιA x) = embA X wt ιA x)
    (hpL : ∀ y ∈ X.B.I.Lf, (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p y ∈ X.B.I.Lf)
    (hpe : ∀ a, p (incl X.B.I (X.eR a)) = 0)
    {h : X.B.I.Gf} (hhK : h ∈ X.B.I.Kset)
    {M : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] Ad D.host.F)}
    (hrep : ∀ x, X.B.I.fmat h *ᵥ embA X wt ιA x = embA X wt ιA (M *ᵥ x))
    (hstab : ∀ x ∈ hat D.host.F (Mq wt), M *ᵥ x ∈ hat D.host.F (Mq wt))
    (i : Fin D.R.k)
    (hv : InMod X.B.I X.B.g (Set.range X.e0 ∪ X.bw '' {j | j.1 < i.1})
      ((X.B.I.fmat ((X.xu u)⁻¹ * h * X.xu u) - 1) *ᵥ X.bw i)) :
    InModL (hat D.host.F (Mq wt)) X.B.g (Fr.b '' {j | j.1 < i.1}) ((M - 1) *ᵥ Fr.b i) := by
  obtain ⟨x, hx, ex⟩ := proj_span hι hL hΛ hinj himg hfix hpL hpe i hv
  obtain ⟨l, hl, e⟩ := act_frame hL hhK hrep i
  obtain ⟨z, hz, ez⟩ := proj_lift hΛ himg hpL hl
  rw [conj_act, e, map_sub, map_smul, hfix, smul_sub,
    smul_comm (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F), ← ez] at ex
  have e3 : (c : D.host.E ⊗[D.host.F] Ad D.host.F) • ((M - 1) *ᵥ Fr.b i) =
      x + (X.B.g : D.host.E ⊗[D.host.F] Ad D.host.F) • z := by
    apply hinj
    rw [embA_add', embA_nat, embA_nat, ex]
    abel
  have hw : (M - 1) *ᵥ Fr.b i ∈ hat D.host.F (Mq wt) := sub_mulVec_in (hstab _ (Fr.b_mem i)) (Fr.b_mem i)
  refine inModL_coprime hcop hw ?_
  rw [e3]
  exact inModL_add hx (inModL_of_mul hz)
