-- Prove2me | solution 1 for PI.ScRefExists.GlueC.glue_holds_var
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:14.723472+00:00
-- url     : https://prove2.me/submissions/a9a492e1-76bd-481b-bff0-494f8c1af32b

import Mathlib
import Definitions.hex_fb.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_HGNsmulRight
import Definitions.hex_93.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_GlueHoldsVar
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b0.hex_ec.Thm_P2M_PI_ScRefExists_GlueA_inclE_mem__77a822732bed
import Theorems.hex_8d.hex_77.Thm_P2M_PI_ScRefExists_GlueB_incl_nsmul__52cd2813db48
import Theorems.hex_43.hex_e2.Thm_PI_ScRefExists_GlueA_hA_incl
import Theorems.hex_4b.hex_55.Thm_PI_ScRefExists_GlueA_hA_smul_left
import Theorems.hex_45.hex_0d.Thm_PI_ScRefExists_GlueA_hA_smul_right
import Theorems.hex_5e.hex_a1.Thm_PI_ScRefExists_GlueA_hG_int
import Theorems.hex_25.hex_06.Thm_PI_ScRefExists_GlueA_incl_add
import Theorems.hex_8c.hex_51.Thm_PI_ScRefExists_GlueA_incl_mem_Lf
import Theorems.hex_84.hex_f2.Thm_PI_ScRefExists_GlueA_incl_nsmul
import Theorems.hex_3a.hex_7b.Thm_PI_ScRefExists_GlueA_incl_smul
import Theorems.hex_38.hex_40.Thm_PI_ScRefExists_GlueA_incl_sub
import Theorems.hex_a8.hex_af.Thm_PI_ScRefExists_GlueA_incl_zero
import Theorems.hex_a1.hex_e6.Thm_PI_ScRefExists_GlueA_natCast_eq
import Theorems.hex_68.hex_b8.Thm_PI_ScRefExists_GlueA_sigA_mem
import Theorems.hex_8d.hex_b2.Thm_PI_ScRefExists_GlueA_sigA_sigA
import Theorems.hex_e5.hex_6b.Thm_PI_ScRefExists_GlueA_smul_mem_Lf
import Theorems.hex_4e.hex_26.Thm_PI_ScRefExists_GlueB_ge_of_nat
import Theorems.hex_01.hex_2a.Thm_PI_ScRefExists_GlueB_hG_nsmul_left
import Theorems.hex_c5.hex_c8.Thm_PI_ScRefExists_GlueB_hG_nsmul_right
import Theorems.hex_77.hex_56.Thm_PI_ScRefExists_GlueB_incl_osmul
import Theorems.hex_82.hex_b5.Thm_PI_ScRefExists_GlueB_mem_L_of
import Theorems.hex_c8.hex_09.Thm_PI_ScRefExists_GlueB_mem_mL
import Theorems.hex_2e.hex_90.Thm_PI_ScRefExists_GlueB_zmod_eps
import Theorems.hex_d3.hex_16.Thm_PI_ScRefExists_GlueB_zmod_of_GE
import Theorems.hex_26.hex_e7.Thm_PI_ScRefExists_GlueB_zmod_sig
import Theorems.hex_60.hex_e6.Thm_PI_ScRefExists_GlueB_zmod_zero
import Theorems.hex_7f.hex_42.Thm_PI_ScRefExists_UnitaryGroupMassFormula_target_of_two
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S
open scoped TensorProduct
open PI PI.ScRefExists PI.ScRefExists.GlueC
open PI.ScRefExists PI.ScRefExists.GlueA PI.ScRefExists.GlueB PI.ScRefExists.Sk
namespace PI.ScRefExists.GlueC
theorem _root_.solution : Glue := by
  intro h1 h2 h3 h4
  apply PI.ScRefExists.UnitaryGroupMassFormula.target_of_two
  intro I g r k e f hg hs hn he hf hef hi
  have hg1 : 1 ≤ g := by omega
  have hc : ∀ x : Fin I.n → I.E, InAt I g 1 (incl I x) → ∃ c : ℕ, Nat.Coprime c g ∧ c • x ∈ I.L := by
    rintro x ⟨c, hcg, hm⟩
    refine ⟨c, hcg, mem_L_of I h3 ?_⟩
    rw [incl_nsmul, ← PI.ScRefExists.UnitaryGroupMassFormula.mL_one]
    exact hm
  choose ce hce hceL using fun a => hc (e a) (hi a).1
  choose cf hcf hcfL using fun a => hc (f a) (hi a).2
  obtain ⟨M, hM, hMef⟩ : ∃ M : ℕ, Nat.Coprime M g ∧ ∀ a, M • e a ∈ I.L ∧ M • f a ∈ I.L := by
    refine ⟨∏ a, ce a * cf a, Nat.coprime_prod_left_iff.2 (fun a _ => Nat.Coprime.mul_left (hce a) (hcf a)),
      fun a => ?_⟩
    obtain ⟨d, hd⟩ : ce a * cf a ∣ ∏ a, ce a * cf a := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    constructor
    · rw [hd, show ce a * cf a * d = (cf a * d) * ce a by ring, mul_smul]
      exact nsmul_mem (hceL a) _
    · rw [hd, show ce a * cf a * d = (ce a * d) * cf a by ring, mul_smul]
      exact nsmul_mem (hcfL a) _
  obtain ⟨Q, -, hQ⟩ := Nat.exists_mul_mod_eq_one_of_coprime hM (by omega : 1 < g)
  obtain ⟨s, hN⟩ : ∃ s : ℕ, M * Q = 1 + g * s :=
    ⟨M * Q / g, by have := Nat.div_add_mod (M * Q) g; rw [hQ] at this; linarith⟩
  have hNE : (M : I.E) * (Q : I.E) = 1 + (g : I.E) * (s : I.E) := by exact_mod_cast hN
  obtain ⟨θ, hθ⟩ := h1 I g hg1 hs
  obtain ⟨ε, hεi, hεe, hεo, hεθ⟩ := h2 I g θ hg1 hs hθ
  obtain ⟨z, b, bd, hz, hb, hez, heb, hzz, hzb, hbb, hspan⟩ :=
    h4 I g r k θ e f M hg1 hs hθ hn he hf hef hM hMef
  simp only [Sk.hG] at hez heb hzz hzb hbb
  obtain ⟨t, ht, hεt⟩ := id hεθ
  obtain ⟨t', ht', hσt⟩ := zmod_sig I g hεθ
  refine ⟨{
    e0 := fun a => incl I (Q • M • e a)
    f0 := fun a => incl I (Q • M • f a)
    z0 := incl I z
    bw := fun i => ε • incl I (b i)
    bwd := fun i => sigA I ε • incl I (bd i)
    ew := ε
    vectorsInLattice := ?_
    basisApprox := ?_
    gramIntegral := ?_
    formsAtZero := ?_
    weightVectorsIntegral := ?_
    ew_idem := hεe
    ew_orth := hεo
    ew_int := hεi
    ew_full := ?_
    bw_w := ?_
    bwd_w := ?_
    bw_dual := ?_
    latticeSpan := ?_ }⟩
  · exact ⟨fun a => ⟨incl_mem_Lf I (nsmul_mem (hMef a).1 Q), incl_mem_Lf I (nsmul_mem (hMef a).2 Q)⟩,
      incl_mem_Lf I hz, fun i => ⟨smul_mem_Lf I hεi (incl_mem_Lf I (hb i).1),
        smul_mem_Lf I (sigA_mem I hεi) (incl_mem_Lf I (hb i).2)⟩⟩
  · intro a
    have key : ∀ x : Fin I.n → I.E, M • x ∈ I.L → InAt I g g (incl I (Q • M • x) - incl I x) := by
      intro x hx
      refine ⟨M, hM, ?_⟩
      have h' : ((M : ℕ) : I.E ⊗[I.F] Af I.F) • (incl I (Q • M • x) - incl I x) =
          ((g : ℕ) : I.E ⊗[I.F] Af I.F) • incl I (s • M • x) := by
        rw [← incl_sub, ← incl_nsmul, ← incl_nsmul]
        congr 1
        funext i
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.natCast_apply, nsmul_eq_mul]
        linear_combination ((M : I.E) * x i) * hNE
      rw [h']
      exact mem_mL I g (incl_mem_Lf I (nsmul_mem hx s))
    exact ⟨key _ (hMef a).1, key _ (hMef a).2⟩
  · intro a b'
    refine ⟨?_, ?_, ?_⟩
    · show ZMod' I g (hA I (incl I (Q • M • e a)) (incl I (Q • M • e b')))
      rw [hA_incl]
      simp only [hG_nsmul_left, hG_nsmul_right, he a b', mul_zero, map_zero]
      exact zmod_zero I g
    · show ZMod' I g (hA I (incl I (Q • M • f a)) (incl I (Q • M • f b')))
      rw [hA_incl]
      simp only [hG_nsmul_left, hG_nsmul_right, hf a b', mul_zero, map_zero]
      exact zmod_zero I g
    · show ZMod' I g (hA I (incl I (Q • M • e a)) (incl I (Q • M • f b')) - if a = b' then 1 else 0)
      rw [hA_incl]
      simp only [hG_nsmul_left, hG_nsmul_right, hef a b']
      split_ifs with hab
      · rw [mul_one, ← map_one (Formalism.UG.inclE (F := I.F) (Af I.F)), ← map_sub]
        apply zmod_of_GE
        apply ge_of_nat I g (s * (M * Q + 1))
        push_cast
        linear_combination ((M : I.E) * (Q : I.E) + 1) * hNE
      · simp only [mul_zero, map_zero, sub_zero]
        exact zmod_zero I g
  · refine ⟨?_, fun a => ⟨?_, ?_⟩⟩
    · show ZMod' I g (hA I (incl I z) (incl I z) + 1)
      rw [hA_incl, ← map_one (Formalism.UG.inclE (F := I.F) (Af I.F)), ← map_add]
      exact zmod_of_GE I g hzz
    · show ZMod' I g (hA I (incl I (Q • M • e a)) (incl I z))
      rw [hA_incl]
      simp only [hG_nsmul_left, (hez a).1, mul_zero, map_zero]
      exact zmod_zero I g
    · show ZMod' I g (hA I (incl I (Q • M • f a)) (incl I z))
      rw [hA_incl]
      simp only [hG_nsmul_left, (hez a).2, mul_zero, map_zero]
      exact zmod_zero I g
  · intro i
    refine ⟨?_, ?_, fun a => ⟨?_, ?_, ?_, ?_⟩⟩
    · show ZMod' I g (hA I (incl I z) (ε • incl I (b i)))
      rw [hA_smul_right, hA_incl]
      exact zmod_eps I g hεθ (hG_int I hz (hb i).1) (hzb i).1
    · show ZMod' I g (hA I (incl I z) (sigA I ε • incl I (bd i)))
      rw [hA_smul_right, hA_incl]
      exact zmod_eps I g (zmod_sig I g hεθ) (hG_int I hz (hb i).2) (hzb i).2
    · show ZMod' I g (hA I (incl I (Q • M • e a)) (ε • incl I (b i)))
      rw [hA_smul_right, hA_incl]
      simp only [hG_nsmul_left, (heb a i).1, mul_zero, map_zero]
      exact zmod_zero I g
    · show ZMod' I g (hA I (incl I (Q • M • f a)) (ε • incl I (b i)))
      rw [hA_smul_right, hA_incl]
      simp only [hG_nsmul_left, (heb a i).2.1, mul_zero, map_zero]
      exact zmod_zero I g
    · show ZMod' I g (hA I (incl I (Q • M • e a)) (sigA I ε • incl I (bd i)))
      rw [hA_smul_right, hA_incl]
      simp only [hG_nsmul_left, (heb a i).2.2.1, mul_zero, map_zero]
      exact zmod_zero I g
    · show ZMod' I g (hA I (incl I (Q • M • f a)) (sigA I ε • incl I (bd i)))
      rw [hA_smul_right, hA_incl]
      simp only [hG_nsmul_left, (heb a i).2.2.2, mul_zero, map_zero]
      exact zmod_zero I g
  · intro y hy
    obtain ⟨u, hu⟩ := hθ.2.2
    have e1 : 1 - ε - sigA I ε = ((g : ℕ) : I.E ⊗[I.F] Af I.F) *
        (Formalism.UG.inclE (F := I.F) (Af I.F) (u : I.E) - t - t') := by
      have hu' := congrArg (Formalism.UG.inclE (F := I.F) (Af I.F)) hu
      rw [map_sub, map_sub, map_one, map_mul, map_natCast] at hu'
      linear_combination hu' - hεt - hσt
    rw [e1, mul_smul]
    exact mem_mL I g (smul_mem_Lf I (sub_mem (sub_mem (inclE_mem' I u) ht) ht') hy)
  · intro i
    show ε • incl I (b i) = ε • ε • incl I (b i)
    rw [smul_smul, hεe]
  · intro i
    show sigA I ε • incl I (bd i) = sigA I ε • sigA I ε • incl I (bd i)
    rw [smul_smul, ← map_mul, hεe]
  · intro i j
    show ZMod' I g (hA I (sigA I ε • incl I (bd i)) (ε • incl I (b j)) - if i = j then ε else 0)
    rw [hA_smul_left, hA_smul_right, sigA_sigA, hA_incl]
    have e2 : ε * (ε * Formalism.UG.inclE (F := I.F) (Af I.F) (Formalism.UG.hform (starRingEnd I.E) I.J (bd i) (b j))) -
        (if i = j then ε else 0) = ε * Formalism.UG.inclE (F := I.F) (Af I.F)
          (Formalism.UG.hform (starRingEnd I.E) I.J (bd i) (b j) - if i = j then 1 else 0) := by
      split_ifs
      · rw [map_sub, map_one, ← mul_assoc, hεe]; ring
      · rw [sub_zero, sub_zero, ← mul_assoc, hεe]
    rw [e2]
    refine zmod_eps I g hεθ (sub_mem (hG_int I (hb i).2 (hb j).1) ?_) (hbb i j)
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · intro y hy
    let S : Set (VA I) := Set.range (fun a => incl I (Q • M • e a)) ∪
      Set.range (fun a => incl I (Q • M • f a)) ∪ {incl I z} ∪ Set.range (fun i => ε • incl I (b i)) ∪
      Set.range (fun i => sigA I ε • incl I (bd i))
    show y ∈ Submodule.span (IntAf I.F I.E) S ⊔ mL I g
    have hSe : ∀ a, incl I (Q • M • e a) ∈ Submodule.span (IntAf I.F I.E) S ⊔ mL I g := fun a =>
      Submodule.mem_sup_left (Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))))
    have hSf : ∀ a, incl I (Q • M • f a) ∈ Submodule.span (IntAf I.F I.E) S ⊔ mL I g := fun a =>
      Submodule.mem_sup_left (Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩)))))
    have hSz : incl I z ∈ Submodule.span (IntAf I.F I.E) S ⊔ mL I g :=
      Submodule.mem_sup_left (Submodule.subset_span (Or.inl (Or.inl (Or.inr rfl))))
    have hSb : ∀ i, ε • incl I (b i) ∈ Submodule.span (IntAf I.F I.E) S ⊔ mL I g := fun i =>
      Submodule.mem_sup_left (Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
    have hSbd : ∀ i, sigA I ε • incl I (bd i) ∈ Submodule.span (IntAf I.F I.E) S ⊔ mL I g := fun i =>
      Submodule.mem_sup_left (Submodule.subset_span (Or.inr ⟨i, rfl⟩))
    let T : Submodule (𝓞 I.E) (Fin I.n → I.E) :=
      { carrier := {x | incl I x ∈ Submodule.span (IntAf I.F I.E) S ⊔ mL I g}
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq, incl_add] at *
          exact add_mem hx hy
        zero_mem' := by
          simp only [Set.mem_ofPred_eq, incl_zero]
          exact zero_mem _
        smul_mem' := fun c x hx => by
          simp only [Set.mem_ofPred_eq] at *
          rw [incl_osmul]
          exact Submodule.smul_mem _ _ hx }
    have memT : ∀ x, incl I x ∈ Submodule.span (IntAf I.F I.E) S ⊔ mL I g → x ∈ T := fun x h => h
    have hgT : gL I g ≤ T := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      refine memT _ ?_
      rw [incl_smul, ← natCast_eq]
      exact Submodule.mem_sup_right (mem_mL I g (incl_mem_Lf I hx))
    have hST : Submodule.span (𝓞 I.E) (Set.range (fun a => M • e a) ∪ Set.range (fun a => M • f a) ∪
        {z} ∪ Set.range (fun i => (θ : I.E) • b i) ∪ Set.range (fun i => star (θ : I.E) • bd i)) ≤ T := by
      refine Submodule.span_le.2 ?_
      rintro _ ((((⟨a, rfl⟩ | ⟨a, rfl⟩) | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · refine memT _ ?_
        have h' : incl I (M • e a) = M • incl I (Q • M • e a) -
            ((g : ℕ) : I.E ⊗[I.F] Af I.F) • incl I (s • M • e a) := by
          rw [← incl_nsmul', ← incl_nsmul, ← incl_sub]
          congr 1
          funext i
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.natCast_apply, nsmul_eq_mul]
          linear_combination (-(M : I.E) * e a i) * hNE
        rw [h']
        exact sub_mem (nsmul_mem (hSe a) M)
          (Submodule.mem_sup_right (mem_mL I g (incl_mem_Lf I (nsmul_mem (hMef a).1 s))))
      · refine memT _ ?_
        have h' : incl I (M • f a) = M • incl I (Q • M • f a) -
            ((g : ℕ) : I.E ⊗[I.F] Af I.F) • incl I (s • M • f a) := by
          rw [← incl_nsmul', ← incl_nsmul, ← incl_sub]
          congr 1
          funext i
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.natCast_apply, nsmul_eq_mul]
          linear_combination (-(M : I.E) * f a i) * hNE
        rw [h']
        exact sub_mem (nsmul_mem (hSf a) M)
          (Submodule.mem_sup_right (mem_mL I g (incl_mem_Lf I (nsmul_mem (hMef a).2 s))))
      · exact memT _ hSz
      · refine memT _ ?_
        have h' : incl I ((θ : I.E) • b i) = ε • incl I (b i) -
            ((g : ℕ) : I.E ⊗[I.F] Af I.F) • (t • incl I (b i)) := by
          rw [incl_smul, smul_smul, ← sub_smul]
          congr 1
          linear_combination -hεt
        rw [h']
        exact sub_mem (hSb i)
          (Submodule.mem_sup_right (mem_mL I g (smul_mem_Lf I ht (incl_mem_Lf I (hb i).1))))
      · refine memT _ ?_
        have h' : incl I (star (θ : I.E) • bd i) = sigA I ε • incl I (bd i) -
            ((g : ℕ) : I.E ⊗[I.F] Af I.F) • (t' • incl I (bd i)) := by
          rw [incl_smul, smul_smul, ← sub_smul]
          congr 1
          linear_combination -hσt
        rw [h']
        exact sub_mem (hSbd i)
          (Submodule.mem_sup_right (mem_mL I g (smul_mem_Lf I ht' (incl_mem_Lf I (hb i).2))))
    have hLT : I.Lf ≤ Submodule.span (IntAf I.F I.E) S ⊔ mL I g := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      show incl I x ∈ _
      exact (sup_le hST hgT) (hspan x hx)
    exact hLT hy
end PI.ScRefExists.GlueC
