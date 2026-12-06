-- Prove2me | solution 1 for GlobalTheory.TermRow.frame_gen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:08:30.361703+00:00
-- url     : https://prove2.me/submissions/562e556e-a33b-4a2c-9a71-be377af217ce

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_be.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalForm
import Theorems.hex_9e.hex_71.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_mem_orth
import Theorems.hex_43.hex_f0.Thm_GlobalTheory_TermRow_Xa_r
import Theorems.hex_5b.hex_dd.Thm_GlobalTheory_TermRow_frF_Xa
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Gen
end GlobalTheory.TypeAsm
end
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Gen
end GlobalTheory.TypeAsm
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.TermRow
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem solution {T : E} (G : Formalism.MainNotions.S.Lat.LFlag S r T) (hT : T ≠ 0) (𝔡 : Ideal (𝓞 E))
    (Λ : Submodule (𝓞 E) S.V) (f : Fin r → S.V)
    (hfe : ∀ a b, S.hT (f a) (G.fl.e b) = if a = b then 1 else 0)
    (hval : ∀ c, ∀ y ∈ Λ, S.hT (f c) y ∈ (aaI 𝔡 c : Submodule (𝓞 E) E))
    (hmem : ∀ a, ∀ x ∈ aaI 𝔡 a, x • G.fl.e a ∈ Λ) (hz : G.fl.z ∈ Λ)
    (hprim : ∀ c : E, c • G.fl.z ∈ Formalism.MainNotions.S.Lat.Lsub Λ G → ∃ o : 𝓞 E, (o : E) = c) :
    GlobalTheory.HermLat.IsFrame (GlobalTheory.TypeAsm.frF G.fl hT) Λ (fun a => (aaI 𝔡 a : Submodule (𝓞 E) E)) := by
  have hXa0 : ∀ a : Fin r, ∀ x ∈ G.fl.Xa a.val, S.hT (f a) x = 0 := by
    intro a x hx
    have hle : G.fl.Xa a.val ≤ LinearMap.ker (S.hT (f a)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      show S.hT (f a) (G.fl.e i) = 0
      rw [hfe, if_neg]
      rintro rfl; exact lt_irrefl _ (show a.val < a.val from hi)
    exact hle hx
  have hXiso : ∀ x ∈ G.fl.X, ∀ y ∈ G.fl.X, S.hT x y = 0 := by
    intro x hx y hy
    have h1 : ∀ a, ∀ y ∈ G.fl.X, S.hT (G.fl.e a) y = 0 := by
      intro a y hy
      have hle : G.fl.X ≤ LinearMap.ker (S.hT (G.fl.e a)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨b, rfl⟩
        exact G.fl.e_iso a b
      exact hle hy
    have hle : G.fl.X ≤ LinearMap.ker (S.hT.flip y) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, rfl⟩
      show S.hT (G.fl.e a) y = 0
      exact h1 a y hy
    simpa using hle hx
  refine ⟨fun a => ?_, ?_⟩
  · ext t
    show t • G.fl.fvec a.castSucc ∈ Λ ⊔ GlobalTheory.HermLat.rs (𝓞 E) ((GlobalTheory.TypeAsm.frF G.fl hT).Xa a.castSucc.val) ↔
      t ∈ (aaI 𝔡 a : Submodule (𝓞 E) E)
    rw [GlobalTheory.TypeAsm.fv_cast, frF_Xa]
    constructor
    · intro ht
      obtain ⟨y, hy, x, hx, hxy⟩ := Submodule.mem_sup.1 ht
      have h1 : S.hT (f a) (t • G.fl.e a) = t := by rw [map_smul, hfe, if_pos rfl, smul_eq_mul, mul_one]
      rw [← hxy, map_add, hXa0 a x hx, add_zero] at h1
      rw [← h1]; exact hval a y hy
    · intro ht
      exact Submodule.mem_sup_left (hmem a t ht)
  · ext t
    show t • G.fl.fvec (Fin.last r) ∈ Λ ⊔ GlobalTheory.HermLat.rs (𝓞 E) ((GlobalTheory.TypeAsm.frF G.fl hT).Xa (Fin.last r).val) ↔
      t ∈ (1 : Submodule (𝓞 E) E)
    rw [GlobalTheory.TypeAsm.fv_last, frF_Xa, Submodule.mem_one]
    constructor
    · intro ht
      obtain ⟨y, hy, x, hx, hxy⟩ := Submodule.mem_sup.1 ht
      have hxX : x ∈ G.fl.X := by rw [← Xa_r]; exact hx
      have hzo : ∀ w ∈ G.fl.X, S.hT w (t • G.fl.z) = 0 := by
        intro w hw
        have hle : G.fl.X ≤ LinearMap.ker (S.hT.flip (t • G.fl.z)) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨a, rfl⟩
          show S.hT (G.fl.e a) (t • G.fl.z) = 0
          rw [map_smul, G.fl.z_orth a, smul_zero]
        simpa using hle hw
      have hyo : ∀ w ∈ G.fl.X, S.hT w y = 0 := by
        intro w hw
        have hy' : y = t • G.fl.z - x := by rw [← hxy]; abel
        rw [hy', map_sub, hzo w hw, hXiso w hw x hxX, sub_zero]
      obtain ⟨o, ho⟩ := hprim t (by
        refine Submodule.mem_inf.2 ⟨?_, ?_⟩
        · refine Submodule.mem_sup.2 ⟨y, Submodule.mem_inf.2 ⟨hy, ?_⟩, x, hxX, hxy⟩
          exact Formalism.MainNotions.LatticeGluingRadicals.p_mem_orth.2 hyo
        · exact Formalism.MainNotions.LatticeGluingRadicals.p_mem_orth.2 hzo)
      exact ⟨o, ho⟩
    · rintro ⟨o, rfl⟩
      apply Submodule.mem_sup_left
      rw [algebraMap_smul]
      exact Λ.smul_mem o hz
