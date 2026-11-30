-- Prove2me | Definitions.hex_d3.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactBlock
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactBlock
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:38:25.555937+00:00
-- url     : https://prove2.me/theorems/d3898c3e-fbfa-5cf1-a384-21e54b4e7399
-- title:
--   Iw Fact Block
-- statement:
--   Definitions and structural lemmas for Iw Fact Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwFactBlock.lean

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_22.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactTorus
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_95.hex_7a.Thm_GlobalTheory_SmGL_exists_levi_mul_unip
import Theorems.hex_75.hex_57.Thm_GlobalTheory_SmGL_leviEmb_mem_parabLower
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_SmGL_mem_unipRad
import Theorems.hex_82.hex_fa.Thm_GlobalTheory_SmGL_parab_le_normalizer
import Theorems.hex_1b.hex_08.Thm_GlobalTheory_SmGL_unipRad_le_parab
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_82.hex_59.Thm_UpperTheory_V_AlgebraTools_factTorus
import Theorems.hex_29.hex_c9.Thm_UpperTheory_V_AlgebraTools_memIwC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
noncomputable section
namespace UpperTheory.V.AlgebraTools.FactBlock
section Blocks
variable {R : Type} [CommRing R] {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
theorem mem_unipRad' {e : (Σ a, m a) ≃ n} {g : GL n R} (h : g ∈ unipRad R e) (a c : n)
    (hac : ¬ blk e a < blk e c) : (g : Matrix n n R) a c = (1 : Matrix n n R) a c := by
  obtain ⟨h1, h2⟩ := mem_unipRad.1 h
  obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨c, j⟩, rfl⟩ := e.surjective c
  simp only [blk_apply, not_lt] at hac
  rcases hac.lt_or_eq with h | h
  · rw [mem_parab_iff.1 h1 a c i j h, one_apply_ne]
    intro h'
    have := e.injective h'
    exact h.ne' (congrArg Sigma.fst this)
  · subst h
    rw [h2]
    simp [Matrix.one_apply]
theorem eq_one_of {e : (Σ a, m a) ≃ n} {g : GL n R} (h : g ∈ unipRad R e) (h' : g ∈ parabLower R e) :
    g = 1 := by
  ext a c
  by_cases hac : blk e a < blk e c
  · have h0 : (g : Matrix n n R) a c = 0 := (mem_parab (e := opp e)).1 h' a c hac
    rw [h0, Units.val_one, one_apply_ne]
    rintro rfl
    exact lt_irrefl _ hac
  · exact mem_unipRad' h a c hac
omit [LinearOrder α] in
theorem levi_entry [LinearOrder α] (e : (Σ a, m a) ≃ n) (p : parab R e) (a c : n) :
    (leviEmb R e (leviProj R e p) : Matrix n n R) a c =
      if blk e a = blk e c then ((p : GL n R) : Matrix n n R) a c else 0 := by
  obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨c, j⟩, rfl⟩ := e.surjective c
  simp only [blk_apply]
  split_ifs with h
  · subst h
    simp
  · exact leviEmb_apply_ne R e _ h i j
end Blocks
section Loc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {C : Subgroup 𝓀[k]ˣ}
theorem mem_KO_iff (g : GL (Fin n) k) :
    g ∈ KO k (Fin n) ↔ (∀ i j, g.val i j ∈ 𝒪[k]) ∧ ∀ i j, (g⁻¹).val i j ∈ 𝒪[k] := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨fun i j => (u.val i j).2, fun i j => ((u⁻¹).val i j).2⟩
  · rintro ⟨h1, h2⟩
    have hi : Function.Injective (RingHom.mapMatrix (m := Fin n) (algebraMap 𝒪[k] k)) :=
      Matrix.map_injective Subtype.val_injective
    refine ⟨⟨Matrix.of fun i j => ⟨_, h1 i j⟩, Matrix.of fun i j => ⟨_, h2 i j⟩, hi ?_, hi ?_⟩, Units.ext rfl⟩
    · rw [map_mul, map_one]; exact g.mul_inv
    · rw [map_mul, map_one]; exact g.inv_mul
variable (C) in

def Good (M : Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ a c, valuation k (M a c) ≤ 1) ∧ (∀ a c, c < a → valuation k (M a c) < 1) ∧
    ∀ a, ∃ c ∈ unitsC k C, (c : k) = M a a
theorem good_of_mem {g : GL (Fin n) k} (h : g ∈ iwC k n C) : Good C g.val := by
  obtain ⟨h1, h2⟩ := ((memIwC k n C).1 g).1 h
  obtain ⟨h3, h4⟩ := mem_iwahori.1 h1
  exact ⟨((mem_KO_iff g).1 h3).1, h4, h2⟩
theorem mem_of_good {g : GL (Fin n) k} (h : Good C g.val) (h' : Good C (g⁻¹).val) : g ∈ iwC k n C :=
  ((memIwC k n C).1 g).2 ⟨mem_iwahori.2 ⟨(mem_KO_iff g).2 ⟨h.1, h'.1⟩, h.2.1⟩, h.2.2⟩
theorem levi_mem {α : Type} {m : α → Type} [Fintype α] [LinearOrder α]
    [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] (e : (Σ a, m a) ≃ Fin n) (p : parab k e)
    (hp : (p : GL (Fin n) k) ∈ iwC k n C) : leviEmb k e (leviProj k e p) ∈ iwC k n C := by
  have key : ∀ p : parab k e, (p : GL (Fin n) k) ∈ iwC k n C → Good C (leviEmb k e (leviProj k e p)).val := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := good_of_mem hp
    refine ⟨fun a c => ?_, fun a c h => ?_, fun a => ?_⟩
    · rw [levi_entry]
      split_ifs
      · exact h1 a c
      · simp
    · rw [levi_entry]
      split_ifs
      · exact h2 a c h
      · simp
    · rw [levi_entry, if_pos rfl]
      exact h3 a
  refine mem_of_good (key p hp) ?_
  rw [← map_inv, ← map_inv]
  exact key p⁻¹ (inv_mem hp)
end Loc
section Main
variable {n : ℕ} (i j : Fin n)
def bl (a : Fin n) : Fin n := if a = j then i else a
def ee : (Σ x : Fin n, {a // bl i j a = x}) ≃ Fin n := Equiv.sigmaFiberEquiv (bl i j)
variable {i j}
theorem lt_of_block_lt (h : (j : ℕ) = i + 1) {a c : Fin n} (hac : bl i j a < bl i j c) : a < c := by
  unfold bl at hac
  split_ifs at hac with h1 h2 h2 <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (C : Subgroup 𝓀[k]ˣ)
def FF (h : (j : ℕ) = i + 1) : LeviFact (iwC k n C) where
  Uf := unipRad k (ee i j)
  Mf := parab k (ee i j) ⊓ parabLower k (ee i j)
  Lf := unipRadLower k (ee i j)
  M_U m hm u hu := (Subgroup.mem_normalizer_iff.1 (parab_le_normalizer k (ee i j) hm.1) u).1 hu
  M_L m hm u hu := (Subgroup.mem_normalizer_iff.1 (parab_le_normalizer k (opp (ee i j)) hm.2) u).1 hu
  uniq u hu m hm l hl e := by
    have hl' : l ∈ parabLower k (ee i j) := unipRad_le_parab k (opp (ee i j)) hl
    have h1 : u = 1 := eq_one_of hu (by
      rw [mul_assoc, mul_eq_one_iff_eq_inv] at e
      rw [e]
      exact inv_mem (mul_mem hm.2 hl'))
    subst h1
    rw [one_mul, mul_eq_one_iff_eq_inv] at e
    refine ⟨rfl, eq_one_of (e := opp (ee i j)) ?_ hm.1⟩
    rw [e]
    exact inv_mem hl
  fact g hg := by
    obtain ⟨F, hU, hM, hL, -⟩ := factTorus k n C
    obtain ⟨u, ⟨hu, hu'⟩, m, ⟨hm, hm'⟩, l, ⟨hl, hl'⟩, rfl⟩ := F.fact g hg
    rw [hU] at hu
    rw [hM] at hm
    rw [hL] at hl
    obtain ⟨t, rfl⟩ := hm
    have hup : u ∈ parab k (ee i j) := mem_parab.2 fun a c hac => ((mem_unipB k).1 hu).1 a c (lt_of_block_lt h hac)
    have hlp : l ∈ parab k (opp (ee i j)) := mem_parab.2 fun a c hac =>
      ((mem_unipB (n := (Fin n)ᵒᵈ) k).1 hl).1 a c (lt_of_block_lt h (a := a) (c := c) hac)
    obtain ⟨u', hu1, e1⟩ := exists_levi_mul_unip k (ee i j) ⟨u, hup⟩
    obtain ⟨l', hl1, e2⟩ := exists_levi_mul_unip k (opp (ee i j)) ⟨l, hlp⟩
    have m1 := levi_mem (ee i j) ⟨u, hup⟩ hu'
    have m2 := levi_mem (opp (ee i j)) ⟨l, hlp⟩ hl'
    have p1 := leviEmb_mem_parab k (ee i j) (leviProj k (ee i j) ⟨u, hup⟩)
    have q1 := leviEmb_mem_parabLower k (ee i j) (leviProj k (ee i j) ⟨u, hup⟩)
    have p2 : leviEmb k (opp (ee i j)) (leviProj k (opp (ee i j)) ⟨l, hlp⟩) ∈ parab k (ee i j) :=
      leviEmb_mem_parabLower k (opp (ee i j)) _
    have q2 : leviEmb k (opp (ee i j)) (leviProj k (opp (ee i j)) ⟨l, hlp⟩) ∈ parabLower k (ee i j) :=
      leviEmb_mem_parab k (opp (ee i j)) _
    have hn := (Subgroup.mem_normalizer_iff.1 (parab_le_normalizer k (ee i j) p1) u').1 hu1
    generalize leviEmb k (ee i j) (leviProj k (ee i j) ⟨u, hup⟩) = x at *
    generalize leviEmb k (opp (ee i j)) (leviProj k (opp (ee i j)) ⟨l, hlp⟩) = y at *
    simp only at e1 e2
    have ht : ∀ a c, a ≠ c → (diagT k (Fin n) t).val a c = 0 := fun a c hac => by
      rw [val_diagT, diagonal_apply_ne _ hac]
    have t1 : diagT k (Fin n) t ∈ parab k (ee i j) := mem_parab.2 fun a c hac => ht a c (lt_of_block_lt h hac).ne'
    have t2 : diagT k (Fin n) t ∈ parabLower k (ee i j) :=
      (mem_parab (e := opp (ee i j))).2 fun a c hac => ht a c (lt_of_block_lt h (a := a) (c := c) hac).ne
    refine ⟨x * u' * x⁻¹, ⟨hn, ?_⟩, x * diagT k (Fin n) t * y,
      ⟨⟨mul_mem (mul_mem p1 t1) p2, mul_mem (mul_mem q1 t2) q2⟩, mul_mem (mul_mem m1 hm') m2⟩, l', ⟨hl1, ?_⟩, ?_⟩
    · rw [← e1]
      exact Subgroup.mul_mem _ hu' (Subgroup.inv_mem _ m1)
    · have : l' = y⁻¹ * l := by rw [e2]; group
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ m2) hl'
    · rw [e1, e2]
      group
end Main
end UpperTheory.V.AlgebraTools.FactBlock


