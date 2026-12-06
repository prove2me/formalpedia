-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.JetEx.VacEqPf.sd_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:48:35.647237+00:00
-- url     : https://prove2.me/submissions/56417dbe-120e-4b8f-99fa-9b771654033a

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Theorems.hex_c2.hex_bb.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_int_iff
import Theorems.hex_6a.hex_b9.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_vec_span
import Theorems.hex_79.hex_bc.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_vec_spanE
import Theorems.hex_a3.hex_d2.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_vec_surj
import Theorems.hex_79.hex_e1.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_mem_lat
import Theorems.hex_03.hex_45.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_stdH_vec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.JetEx GlobalTheory.Mem.Col2.JetEx.VacEqPf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2.JetEx
variable {D : D7} {X : Fields} (s : Seam D X)
namespace GlobalTheory.Mem.Col2.JetEx.VacEqPf
theorem _root_.solution (hok : s.Ok) {n : ℕ} {N : Submodule (𝓞 X.E) (Sp X.E n)} (hN : IsSdLat N) :
    (letI := D.host.cmStar; IsSDLat D.host.E n (s.lat N)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨S, hS⟩ := hN.1.fg
    have h : s.lat N = Submodule.span (𝓞 D.host.E) (vec s '' (S : Set (Sp X.E n))) := by
      apply le_antisymm
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨x, hx, rfl⟩
        exact vec_span s _ (by rw [hS]; exact hx)
      · refine Submodule.span_mono (Set.image_mono ?_)
        rw [← hS]
        exact Submodule.subset_span
    rw [h]
    exact Submodule.fg_span (S.finite_toSet.image _)
  · rw [eq_top_iff]
    intro y _
    have h1 : (fun i => s.iE.symm (y i) : Sp X.E n) ∈ Submodule.span X.E (N : Set (Sp X.E n)) := by
      rw [hN.1.span_eq_top]; trivial
    have h2 := vec_spanE s _ h1
    rw [vec_surj s] at h2
    exact Submodule.span_mono (fun z hz => Submodule.subset_span hz) h2
  · intro y
    constructor
    · intro hy x hx
      obtain ⟨y₀, hy₀, rfl⟩ := (mem_lat s N y).1 hy
      obtain ⟨x₀, hx₀, rfl⟩ := (mem_lat s N x).1 hx
      rw [stdH_vec s hok, int_iff s]
      have h1 : y₀ ∈ dual (hStd X.E n) N := by rw [hN.2]; exact hy₀
      exact Submodule.mem_one.1 ((mem_dual N y₀).1 h1 x₀ hx₀)
    · intro h
      refine (mem_lat s N y).2 ⟨fun i => s.iE.symm (y i), ?_, vec_surj s y⟩
      have hd : IsUnimodular (hStd X.E n) N := hN.2
      unfold IsUnimodular at hd
      rw [← hd, mem_dual]
      intro x₀ hx₀
      have h1 := h (vec s x₀) ((mem_lat s N _).2 ⟨x₀, hx₀, rfl⟩)
      rw [← vec_surj s y, stdH_vec s hok, int_iff s] at h1
      exact Submodule.mem_one.2 h1
end GlobalTheory.Mem.Col2.JetEx.VacEqPf
