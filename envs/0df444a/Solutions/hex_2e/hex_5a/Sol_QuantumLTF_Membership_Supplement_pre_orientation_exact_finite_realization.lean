-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.pre_orientation_exact_finite_realization
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:30:43.958207+00:00
-- url     : https://prove2.me/submissions/0dba2a69-213f-4282-89d5-83933f1bfc25

import Theorems.hex_7b.hex_4c.Thm_section5_reversible_circuit_permutation
import Theorems.hex_40.hex_e8.Thm_QuantumLTF_Membership_Supplement_allocate_tomography_active_samples
import Theorems.hex_f0.hex_ca.Thm_QuantumLTF_Membership_Supplement_clean_three_query_amplitudes
import Theorems.hex_11.hex_14.Thm_QuantumLTF_Membership_Supplement_append_three_plain_queries
import Theorems.hex_de.hex_08.Thm_QuantumLTF_Membership_Supplement_seed_then_tomography_selection
import Theorems.hex_90.hex_00.Thm_QuantumLTF_Membership_Supplement_retained_register_spectator_injection
import Theorems.hex_30.hex_24.Thm_QuantumLTF_Membership_Supplement_pre_orientation_output_law_from_basis_action
import Theorems.hex_85.hex_7d.Thm_QuantumLTF_Membership_Supplement_split_around_physical_register
import Theorems.hex_e2.hex_78.Thm_QuantumLTF_Membership_Supplement_compile_physical_tomography_post
import Theorems.hex_53.hex_17.Thm_QuantumLTF_Membership_Supplement_reversible_amplitude_pullback
import Theorems.hex_27.hex_2d.Thm_QuantumLTF_Membership_Supplement_retained_spectator_exact_marginal
import Theorems.hex_63.hex_e0.Thm_QuantumLTF_Membership_Supplement_place_exact_comparator_scratch
import Theorems.hex_47.hex_66.Thm_QuantumLTF_Membership_Supplement_compile_physical_post_with_protected_wires
import Theorems.hex_cc.hex_6e.Thm_QuantumLTF_Membership_Supplement_exact_orientation_input_subregisters
import Theorems.hex_a7.hex_7b.Thm_QuantumLTF_Membership_Supplement_prepare_one_flag
import Theorems.hex_4b.hex_f5.Thm_QuantumLTF_Membership_Supplement_partition_direction_copy_wires
import Theorems.hex_06.hex_e3.Thm_QuantumLTF_Membership_Supplement_direction_coordinate_embedding
import Theorems.hex_02.hex_57.Thm_QuantumLTF_Membership_Supplement_preselection_input_factor
import Theorems.hex_be.hex_f3.Thm_QuantumLTF_Membership_Supplement_selected_tensor_three_queries
import Theorems.hex_0f.hex_51.Thm_QuantumLTF_Membership_Supplement_estimate_vector_injective
import Theorems.hex_45.hex_9d.Thm_QuantumLTF_Membership_Supplement_pack_disjoint_qubit_registers
import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Definitions.hex_e2.hex_b0.Def_QuantumLTF_Membership_Supplement_padDensity
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
import Definitions.hex_f1.hex_a6.Def_Section5Verified_Section5MixedQEXMeasurement
set_option autoImplicit false
open Matrix QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
open Section5OrientationLayout

-- import Definitions.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks

set_option maxHeartbeats 6000000
set_option linter.all false

open Thm49Primitives Thm410Router

private theorem physical_action_mul {N : ℕ} (A B : Matrix (Qubits N) (Qubits N) ℂ)
    (u : EuclideanSpace ℂ (Qubits N)) :
    act (A*B) u = act A (act B u) := by simp [act, Matrix.mulVec_mulVec]

private theorem physical_ket_entry {N : ℕ} (A : Matrix (Qubits N) (Qubits N) ℂ)
    (x y : Qubits N) : act A (ket x) y = A y x := by
  simp [act,ket,PiLp.single_apply,Matrix.mulVec,dotProduct,Fintype.sum_ite_eq']

private theorem physical_fpVal_cast {N r t : ℕ} (H : r=t) (f : ℕ)
    (w : Fin t → Fin N) (z : Qubits N) :
    fpVal r f (fun i => z (w (i.cast H))) = fpVal t f (z ∘ w) := by subst t; rfl

open Classical in
theorem solution (n K q s m : ℕ) (hn : 2 ≤ n) (hs : n ≤ 2^s)
    (P : HKOT23.PureTomography (Nat.clog 2 n) m) (hm : m ≤ K)
    (hP : P.HasSelectionSemantics) (hwidth : 0 < P.width) :
        let b := Nat.clog 2 n
        ∃ (e : ℕ) (cq : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) (K * s + e))
          (a : ℕ) (ι : Fin n ↪ Qubits b)
          (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Qubits b))
          (place : Fin (width n q a) ↪ Fin (K*s+e))
          (pp₀ : Circuit gatesRev (K*s+e)),
          Uncontrolled cq ∧ ForwardOnly cq ∧ cq.queryCount 0 ≤ 3 ∧
          a+1 = P.width ∧ cq.gateCount ≤ P.seedBits+P.selection.size ∧
          pp₀.size ≤ 1+P.post.size+(2*(16*(2*a+n+2)+6)*(n*(a+2)*(a+2))+3*(n*(a+1))) ∧
            ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
              ‖u w‖ = 1 ∧ (∀ i, u w (ι i) = (w i : ℂ)) ∧
              (pp₀.unitary * cq.unitary (fun _ => U)) ∈ Matrix.unitaryGroup (Qubits (K*s+e)) ℂ ∧
              let T := Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace)
              let p : T → ℝ := fun t =>
                (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
                (∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ (u w).ofLp) (t.2.1 j))) *
                Complex.normSq (P.post.unitary t.2.2 (P.input t.1 t.2.1))
              ∃ (x : T → Fin n → Qubits (a+1))
                (label : ({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) → T)
                (amp : ({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) → ℂ),
                (∀ t, estimateVector P.fractionalBits (x t) =
                  let r := (WithLp.toLp 2 fun i : Fin n => readFp (P.realWires (ι i)) P.fractionalBits t.2.2 :
                    EuclideanSpace ℝ (Fin n))
                  let im := (WithLp.toLp 2 fun i : Fin n => readFp (P.imagWires (ι i)) P.fractionalBits t.2.2 :
                    EuclideanSpace ℝ (Fin n))
                  if ‖im‖ ≤ ‖r‖ then r else im) ∧
                (∀ t, (∑ g : {l : Fin (K*s+e) // l ∉ Set.range place} → Bool,
                    if label g = t then Complex.normSq (amp g) else 0) = p t) ∧
                ∀ (eqv : Qubits (K*s+e) ≃
                      (({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) × Qubits (width n q a))),
                  (∀ z, (eqv z).2 = z ∘ place) →
                  (∀ z i, (eqv z).1 i = z i.1) →
                  let V := pp₀.unitary * cq.unitary (fun _ => U)
                  let ψ : EuclideanSpace ℂ (Qubits (K*s+e)) :=
                    WithLp.toLp 2 fun z =>
                      if ∀ j : Fin e, z (Fin.natAdd (K*s) j) = false then
                        ∏ k : Fin K, dirAmp s w (splitReg K s (fun i => z (i.castAdd e)) k)
                      else 0
                  ∀ g i, act V ψ (eqv.symm (g,i)) =
                    if ((split n q a) i).1 = estimateBits (x (label g)) then
                      amp g * section5_three_qex_state (q:=q) w (((split n q a) i).2)
                    else 0 := by 
  intro b
  classical
  have hb : n ≤ 2^b := Nat.le_pow_clog (by decide : 1 < 2) _
  have hb' : b ≤ s := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hs
  obtain ⟨kd,rfl⟩ : ∃ kd, K=m+kd := ⟨K-m,by omega⟩
  obtain ⟨h,rfl⟩ : ∃ h, s=h+b := ⟨s-b,by omega⟩
  let a := P.width-1
  have ha : a+1 = P.width := by dsimp [a]; omega
  let K := m+kd
  let s := h+b
  let N := K*s
  let nSel := P.seedBits+m*b+P.selectionAncillas
  let nPost := P.seedBits+m*b+P.workspace
  let nCmp := 2*a+n+2
  let nAnc := 2*a+n+3
  let big := P.workspace+nCmp+nAnc+2
  let O := width n q a
  let extra := P.seedBits+P.selectionAncillas+big+O
  let whole := N+extra
  obtain ⟨sam,sel,bigPost,place,hSam,hSeedPost,hSamPost,hSelAnc,hPlace,hSeed,hSelWork,hPostWork,hPlaceBig⟩ :=
    allocate_tomography_active_samples K m s b h P.seedBits P.selectionAncillas big O
      (by dsimp [K]; omega) rfl
  let recast : Fin (nPost+nCmp+nAnc+2) ≃ Fin (P.seedBits+m*b+big) := finCongr (by dsimp [nPost,big]; omega)
  let allPost := recast.toEmbedding.trans bigPost
  obtain ⟨post,work,anc,one,temp,hPostAll,hWorkAll,hAncAll,hOneAll,hTempAll,hWorkPost,hAncPost,
    hOnePost,hTempPost,hWorkAnc,hOneWork,hTempWork,hTempAnc,hOneAnc,hOneTemp,hPost⟩ :=
    place_exact_comparator_scratch nPost nCmp nAnc whole allPost
  obtain ⟨dst,Q,hDstQ,hQQ,hDstPlace,hQPlace,hIdleDst,hIdleQ,hSplit⟩ :=
    exact_orientation_input_subregisters n q a whole place
  obtain ⟨dorm,hDormRead,hDormLt,hHighDorm,hLowDorm,hCover⟩ :=
    partition_direction_copy_wires m kd h b extra
  obtain ⟨iota,hiota⟩ := direction_coordinate_embedding n b hb
  let u (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Qubits b) :=
    WithLp.toLp 2 (dirAmp b w)
  have notPlaceSel (i : Fin O) : place i ∉ Set.range sel := (hPlace i).1
  have notPlacePost (i : Fin O) : place i ∉ Set.range allPost := by
    rintro ⟨j,hj⟩
    exact (hPlace i).2 ⟨recast j,hj⟩
  have disjoint (i j : Fin whole) (hi : i ∈ Set.range place) (hj : j ∈ Set.range allPost) : i ≠ j := by
    obtain ⟨k,rfl⟩ := hi
    intro H
    exact notPlacePost k (H ▸ hj)
  have hDstPost (i : Fin (n*(a+1))) : dst i ∉ Set.range post := by
    rintro ⟨j,hj⟩
    exact disjoint _ _ (hDstPlace i) (hPostAll j) hj.symm
  have hDstWork (i : Fin (n*(a+1))) : dst i ∉ Set.range work := by
    rintro ⟨j,hj⟩
    exact disjoint _ _ (hDstPlace i) (hWorkAll j) hj.symm
  let locked : Set (Fin whole) := {i | ∃ j, i ∈ Set.range (Q j)}
  have outsidePost (i : Fin whole) (hi : i ∈ Set.range allPost) : i ∉ locked := by
    rintro ⟨j,l,hl⟩
    exact disjoint _ _ (hQPlace j l) hi hl
  obtain ⟨pp,π,postPerm,ppSize,hπ,hPostPerm,hLocked,hIndependent,hRCAct⟩ :=
    compile_physical_post_with_protected_wires P ha iota post work anc dst one temp
      hWorkPost hAncPost hDstPost hOnePost hTempPost locked
      (fun i => outsidePost _ (hPostAll i)) (fun i => outsidePost _ (hWorkAll i))
      (fun i => outsidePost _ (hAncAll i))
      (fun i ⟨j,h⟩ => hDstQ i j h) (outsidePost _ hOneAll) (outsidePost _ hTempAll)
      hOneAnc (fun i h => disjoint _ _ (hDstPlace i) hOneAll h.symm)
      hWorkAnc hTempWork hTempAnc hOneTemp hOneWork hDstWork
  obtain ⟨C,hC,hCAct⟩ := seed_then_tomography_selection P hP
  obtain ⟨Csel,hCsel,hCselUnitary,_⟩ := embed_physical_circuit C sel
  obtain ⟨cq,hU,hF,hQn,hGate,hCQ⟩ := append_three_plain_queries Csel Q
  refine ⟨extra,cq,a,iota,u,place,pp,hU,hF,hQn.le,ha,by rw [hGate,hCsel,hC],ppSize,?_⟩
  intro w hw U hUQ
  have hActDir := active_direction_amplitude_factor h b m kd hb w hw
  refine ⟨hActDir.1,hiota w,?_,?_⟩
  · have Hc : cq.unitary (fun _ => U) ∈ Matrix.unitaryGroup (Qubits whole) ℂ := by
      rw [hCQ]
      exact mul_mem (mul_mem (mul_mem (embedOp_mem_unitaryGroup hUQ.1 _)
        (embedOp_mem_unitaryGroup hUQ.1 _)) (embedOp_mem_unitaryGroup hUQ.1 _))
        (circuit_unitary_mem_unitaryGroup _)
    have Hpp : pp.unitary = permMat π := by
      ext y z
      have E := congrFun (congrArg WithLp.ofLp (hπ z)) y
      change act pp.unitary (ket z) y = ket (π z) y at E
      rw [physical_ket_entry] at E
      simpa [ket,PiLp.single_apply,permMat,eq_comm] using E
    rw [Hpp]
    exact mul_mem (permMat_mem_unitaryGroup π.bijective) Hc
  let readSeed (i : Fin P.seedBits) : Fin nSel := (i.castAdd (m*b)).castAdd P.selectionAncillas
  let readSample (j : Fin m) (i : Fin b) : Fin nSel :=
    (Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.selectionAncillas
  let readWork (i : Fin P.selectionAncillas) : Fin nSel := Fin.natAdd (P.seedBits+m*b) i
  let lo (j : Fin m) (i : Fin b) : Fin whole :=
    (finProdFinEquiv (j.castAdd kd,Fin.natAdd h i)).castAdd extra
  let hi (j : Fin m) (i : Fin h) : Fin whole :=
    (finProdFinEquiv (j.castAdd kd,i.castAdd b)).castAdd extra
  have hLow (j : Fin m) (i : Fin b) : sel (readSample j i) = lo j i :=
    ((hSamPost _).1).trans (hSam j i)
  have hlo_lt (j : Fin m) (i : Fin b) : (lo j i).val < N :=
    (finProdFinEquiv (j.castAdd kd,Fin.natAdd h i)).isLt
  have hSeedRead (i : Fin P.seedBits) :
      post ((i.castAdd (m*b)).castAdd P.workspace) = sel (readSeed i) := by
    rw [hPost,hSeedPost]
    change bigPost _ = bigPost _
    congr 1
  have hSampleRead (j : Fin m) (i : Fin b) :
      post ((Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.workspace) =
        sel (readSample j i) := by
    rw [hPost]
    have E : recast (((((Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.workspace).castAdd nCmp).castAdd nAnc).castAdd 2) =
        (Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd big := Fin.ext rfl
    change bigPost _ = sel (readSample j i)
    calc
      _ = bigPost ((Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd big) := congrArg bigPost E
      _ = sam (finProdFinEquiv (j,i)) := (hSamPost _).2
      _ = _ := (hSamPost _).1.symm
  have case_sel {H : Fin whole → Prop} (hp : ∀ i, H (sel (readSeed i)))
      (hx : ∀ j i, H (sel (readSample j i))) (hw : ∀ i, H (sel (readWork i))) :
      ∀ i, H (sel i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · exact hp j
      · obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective j
        exact hx j l
    · exact hw j
  have hBigMem (i : Fin whole) (H : i ∈ Set.range allPost) : i ∈ Set.range bigPost := by
    obtain ⟨j,rfl⟩ := H
    exact ⟨recast j,rfl⟩
  have hCore (j : Fin (P.seedBits+m*b)) :
      bigPost (j.castAdd big) = post (j.castAdd P.workspace) := by
    rw [hPost]
    change bigPost _ = bigPost _
    congr 1
  have hUnusedPost (z : Fin whole) (hz : z ∈ Set.range allPost) (hp : z ∉ Set.range post) :
      N ≤ z.val ∧ z ∉ Set.range sel := by
    refine ⟨?_,?_⟩
    · obtain ⟨j,rfl⟩ := hBigMem z hz
      revert hp
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro H
        exact False.elim (H ⟨_,(hCore j).symm⟩)
      · intro _
        exact hPostWork j
    · rintro ⟨j,Hj⟩
      have E : ∀ j, sel j ≠ z := case_sel (H := fun y => y ≠ z)
        (fun i E => hp ⟨_,(hSeedRead i).trans E⟩)
        (fun i l E => hp ⟨_,(hSampleRead i l).trans E⟩)
        (fun i E => hSelAnc i (E.symm ▸ hBigMem z hz))
      exact E j Hj
  have hPostWorkRange (i : Fin P.workspace) :
      post (Fin.natAdd (P.seedBits+m*b) i) ∉ Set.range sel ∧
        N ≤ (post (Fin.natAdd (P.seedBits+m*b) i)).val := by
    have Hidx : recast ((((Fin.natAdd (P.seedBits+m*b) i).castAdd nCmp).castAdd nAnc).castAdd 2) =
        Fin.natAdd (P.seedBits+m*b)
          (((i.castAdd nCmp).castAdd nAnc).castAdd 2) := Fin.ext rfl
    have E : post (Fin.natAdd (P.seedBits+m*b) i) =
        bigPost (Fin.natAdd (P.seedBits+m*b)
          (((i.castAdd nCmp).castAdd nAnc).castAdd 2)) := by
      rw [hPost]
      exact congrArg bigPost Hidx
    refine ⟨?_,E ▸ hPostWork _⟩
    rintro ⟨j,hj⟩
    let dest := post (Fin.natAdd (P.seedBits+m*b) i)
    have D : ∀ j, sel j ≠ dest := case_sel (H := fun y => y ≠ dest)
      (fun t H => by
        have J := post.injective ((hSeedRead t).trans H)
        have E := congrArg Fin.val J
        change t.val = P.seedBits+m*b+i.val at E
        exact t.isLt.not_ge (by omega))
      (fun t l H => by
        have J := post.injective ((hSampleRead t l).trans H)
        have E := congrArg Fin.val J
        change P.seedBits+(finProdFinEquiv (t,l)).val = P.seedBits+m*b+i.val at E
        have hIndex := (finProdFinEquiv (t,l)).isLt
        omega)
      (fun t H => hSelAnc t (H.symm ▸ hBigMem dest (hPostAll (Fin.natAdd (P.seedBits+m*b) i))))
    exact D j hj
  have hDormNoSel (i : Fin (kd*s)) : dorm i ∉ Set.range sel := by
    rintro ⟨j,H⟩
    have J : ∀ j, sel j ≠ dorm i := case_sel (H := fun y => y ≠ dorm i)
      (fun j E => Nat.not_lt_of_ge (E ▸ hSeed j) (hDormLt i))
      (fun j l E => (hLowDorm j l).1 ⟨i,E.symm.trans (hLow j l)⟩)
      (fun j E => Nat.not_lt_of_ge (E ▸ hSelWork j) (hDormLt i))
    exact J j H
  have hHigh (j : Fin m) (i : Fin h) : hi j i ∉ Set.range sel ∧ hi j i ∉ Set.range dorm := by
    refine ⟨?_,(hHighDorm j i).2⟩
    rintro ⟨r,Hr⟩
    have J : ∀ r, sel r ≠ hi j i := case_sel (H := fun y => y ≠ hi j i)
      (fun r H => by
        have E : N ≤ (hi j i).val := by rw [← H]; exact hSeed r
        exact Nat.not_lt_of_ge E (hHighDorm j i).1)
      (fun r l H => (hLowDorm r l).2 j i (H.symm.trans (hLow r l)))
      (fun r H => by
        have E : N ≤ (hi j i).val := by rw [← H]; exact hSelWork r
        exact Nat.not_lt_of_ge E (hHighDorm j i).1)
    exact J r Hr
  have placeNoDorm (i : Fin O) : place i ∉ Set.range dorm := by
    rintro ⟨j,H⟩
    exact Nat.not_lt_of_ge (H.symm ▸ hPlaceBig i) (hDormLt j)
  have hQe (j : Fin 3) (i : Fin (n*q+1)) : Q j i ∉ Set.range sel := by
    obtain ⟨l,hl⟩ := hQPlace j i
    rw [← hl]
    exact notPlaceSel l
  have hQd (j : Fin 3) (i : Fin (n*q+1)) : Q j i ∉ Set.range dorm := by
    obtain ⟨l,hl⟩ := hQPlace j i
    rw [← hl]
    exact placeNoDorm l
  let I := Unit ⊕ (Unit ⊕ Fin 3)
  let arity : I → ℕ
    | .inl _ => nSel
    | .inr (.inl _) => kd*s
    | .inr (.inr _) => n*q+1
  let wires : ∀ i : I, Fin (arity i) ↪ Fin whole
    | .inl _ => sel
    | .inr (.inl _) => dorm
    | .inr (.inr j) => Q j
  have hDisj : ∀ i j : I, i ≠ j → ∀ t, wires i t ∉ Set.range (wires j) := by
    rintro (⟨⟩ | (⟨⟩ | i)) (⟨⟩ | (⟨⟩ | j)) H r Hr
    · exact H rfl
    · obtain ⟨v,hv⟩ := Hr
      exact hDormNoSel v ⟨r,hv.symm⟩
    · obtain ⟨v,hv⟩ := Hr
      exact hQe j v ⟨r,hv.symm⟩
    · exact hDormNoSel r Hr
    · exact H rfl
    · obtain ⟨v,hv⟩ := Hr
      exact hQd j v ⟨r,hv.symm⟩
    · exact hQe i r Hr
    · exact hQd i r Hr
    · exact hQQ i j (fun h => H (by rw [h])) r Hr
  obtain ⟨pack,hPack,hBlank,hPackAll⟩ := pack_disjoint_qubit_registers arity wires hDisj
  let Qb := Qubits (n*q+1)
  let QQ := Qb × Qb × Qb
  let S := Qubits P.seedBits × (Fin m → Qubits b)
  let D := Qubits (kd*s)
  let T := Qubits P.seedBits × (Fin m → Qubits b) × Qubits nPost
  let G := {l : Fin whole // l ∉ Set.range place} → Bool
  let X := DataWire n a → Bool
  let ψ : EuclideanSpace ℂ (Qubits whole) := WithLp.toLp 2 fun z =>
    if ∀ i : Fin extra, z (Fin.natAdd N i)=false then
      ∏ j : Fin K, dirAmp s w (splitReg K s (z ∘ Fin.castAdd extra) j)
    else 0
  let βv : EuclideanSpace ℂ (Qubits nSel) := WithLp.toLp 2 fun z =>
    if (∀ i, z (readSeed i)=false) ∧ (∀ i, z (readWork i)=false) then
      ∏ j, u w (fun i => z (readSample j i)) else 0
  let dormant (d : D) : ℂ := ∏ j : Fin kd, dirAmp s w (splitReg kd s d j)
  let selected (t : S) : Qubits nSel :=
    Fin.append (Fin.append t.1 (HKOT23.PureTomography.flatSamples t.2)) (fun _ => false)
  let readEx (q : QQ) : Fin 3 → Qb := ![q.1,q.2.1,q.2.2]
  let packIn (t : S) (d : D) (q : QQ) : Qubits whole :=
    pack (fun
      | .inl _ => selected t
      | .inr (.inl _) => d
      | .inr (.inr j) => readEx q j)
  have readSel (t : S) (d : D) (q : QQ) : packIn t d q ∘ sel = selected t :=
    hPack _ (.inl ())
  have readDorm (t : S) (d : D) (q : QQ) : packIn t d q ∘ dorm = d :=
    hPack _ (.inr (.inl ()))
  have readQuery (t : S) (d : D) (q : QQ) (j : Fin 3) : packIn t d q ∘ Q j = readEx q j :=
    hPack _ (.inr (.inr j))
  let clean (y : Qubits whole) :=
    ∀ i, i ∉ Set.range sel → i ∉ Set.range dorm → i ∉ locked → y i = false
  have packClean (t : S) (d : D) (q : QQ) : clean (packIn t d q) := by
    intro i he hd hl
    apply hBlank
    rintro (j|(j|j))
    · exact he
    · exact hd
    · exact fun E => hl ⟨j,E⟩
  let c : ℂ := (((Real.sqrt 2)⁻¹ ^ P.seedBits : ℝ) : ℂ)
  let born (t : S) : ℂ :=
    c * ∏ j, act (P.basisCircuit t.1 j).unitary (u w) (t.2 j)
  have hCnorm : Complex.normSq c = (Fintype.card (Qubits P.seedBits):ℝ)⁻¹ :=
    (hCAct (u w) (fun _ => false) (fun _ _ => false) (fun _ => false)).1
  let before := act (cq.unitary (fun _ => U)) ψ
  let Eamp : QQ → ℂ := section5_three_qex_state (q:=q) w
  have before_formula (y : Qubits whole) :
      before y = if clean y then (act C.unitary βv (y ∘ sel))*dormant (y ∘ dorm)*
        (∏ j, qexKet (q:=q) w (y ∘ Q j)) else 0 := by
    have Hψ (y : Qubits whole) : ψ y =
        (if ∀ i, i ∉ Set.range sel → i ∉ Set.range dorm → y i = false then
          βv (y ∘ sel)*dormant (y ∘ dorm) else 0) :=
      preselection_input_factor P w hw hb sel dorm hLow hSeed hSelWork hHigh hDormLt hDormRead hCover y
    have H0 : ψ = (WithLp.toLp 2 fun y =>
        if ∀ i, i ∉ Set.range sel → i ∉ Set.range dorm → y i = false then
          βv (y ∘ sel)*dormant (y ∘ dorm) else 0) :=
      WithLp.ofLp_injective 2 (funext Hψ)
    show act (cq.unitary (fun _ => U)) ψ y = _
    rw [hCQ,hCselUnitary,H0]
    have Hclean : clean y ↔
        ∀ i, i ∉ Set.range sel → i ∉ Set.range dorm → (∀ j, i ∉ Set.range (Q j)) → y i = false := by
      constructor
      · intro H i hs hd hr
        exact H i hs hd (fun ⟨j,hj⟩ => hr j hj)
      · intro H i hs hd hr
        exact H i hs hd (fun j hj => hr ⟨j,hj⟩)
    have H := selected_tensor_three_queries sel dorm Q hDormNoSel hQe hQd hQQ C.unitary U w hUQ βv dormant y
    by_cases hc : clean y
    · rw [if_pos hc]
      simpa only [if_pos (Hclean.mp hc)] using H
    · rw [if_neg hc]
      simpa only [if_neg (mt Hclean.mpr hc)] using H
  have exProd (examples : QQ) : (∏ j : Fin 3, qexKet (q:=q) w (readEx examples j)) = Eamp examples := by
    simp [Fin.prod_univ_three,readEx,Eamp,section5_three_qex_state,tensorVec,mul_assoc]
  have factorC (r : Qubits P.seedBits) (x : Fin m → Qubits b)
      (z : Qubits P.selectionAncillas) :
      act C.unitary βv (Fin.append (Fin.append r (HKOT23.PureTomography.flatSamples x)) z) =
        if z = (fun _ => false) then c * ∏ j, act (P.basisCircuit r j).unitary (u w) (x j) else 0 := by
    simpa only [βv,c,readSeed,readWork,readSample,Function.Embedding.trans_apply,Fin.castAddEmb_apply]
      using (hCAct (u w) r x z).2
  have preIn (t : S) (d : D) (q : QQ) :
      before (packIn t d q) = born t*dormant d*Eamp q := by
    rw [before_formula,if_pos (packClean t d q),readSel,readDorm]
    simp only [readQuery,exProd]
    rw [show selected t = _ from rfl, factorC, if_pos rfl]
  let rs (y : Qubits whole) : Qubits P.seedBits := fun i => y (sel (readSeed i))
  let xs (y : Qubits whole) : Fin m → Qubits b := fun j i => y (sel (readSample j i))
  let ws (y : Qubits whole) : Qubits P.selectionAncillas := fun i => y (sel (readWork i))
  have readEvery (y : Qubits whole) :
      y ∘ sel = Fin.append (Fin.append (rs y) (HKOT23.PureTomography.flatSamples (xs y))) (ws y) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · rw [Fin.append_left]; rfl
      · obtain ⟨⟨d,l⟩,rfl⟩ := finProdFinEquiv.surjective j
        rw [Fin.append_right]
        simp only [HKOT23.PureTomography.flatSamples,Equiv.symm_apply_apply]
        rfl
    · rw [Fin.append_right]; rfl
  have preZero (y : Qubits whole) (H : ∀ t d q, packIn t d q ≠ y) : before y = 0 := by
    rw [before_formula]
    by_cases h : clean y
    · rw [if_pos h,readEvery]
      have hA := factorC (rs y) (xs y) (ws y)
      by_cases hwz : ws y = (fun _ => false)
      · exfalso
        let t := (rs y,xs y)
        let d := y ∘ dorm
        let q := (y ∘ Q 0,y ∘ Q 1,y ∘ Q 2)
        apply H t d q
        have hPacked := hPackAll y (by
          intro i hi
          exact h i (hi (.inl ())) (hi (.inr (.inl ()))) (fun ⟨j,hj⟩ => hi (.inr (.inr j)) hj))
        refine (congrArg pack ?_).trans hPacked
        funext j
        rcases j with j | j
        · change selected t = y ∘ sel
          rw [readEvery,hwz]
        · rcases j with j | j
          · rfl
          · change readEx q j = y ∘ Q j
            fin_cases j <;> rfl
      · rw [hA,if_neg hwz,zero_mul,zero_mul]
    · rw [if_neg h]
  let out (t : S) (d : D) (q : QQ) : Qubits whole := π (packIn t d q)
  have noPlaceQuery (i : Fin whole) (h : i ∉ Set.range place) : i ∉ locked := by
    rintro ⟨j,l,rfl⟩
    exact h (hQPlace j l)
  have packPost (t : S) (d : D) (q : QQ) : packIn t d q ∘ post = P.input t.1 t.2 := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · change packIn t d q (post ((i.castAdd (m*b)).castAdd P.workspace)) = _
        rw [hSeedRead,show packIn t d q (sel (readSeed i)) = selected t (readSeed i) from congrFun (readSel t d q) _]
        simp only [HKOT23.PureTomography.input,selected,readSeed,Fin.append_left]
        rw [Fin.append_left]
      · obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective i
        change packIn t d q (post ((Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.workspace)) = _
        rw [hSampleRead,show packIn t d q (sel (readSample j i)) = selected t (readSample j i)
          from congrFun (readSel t d q) _]
        simp [HKOT23.PureTomography.input,selected,readSample]
    · change packIn t d q (post (Fin.natAdd (P.seedBits+m*b) j)) =
        Fin.append (Fin.append t.1 (HKOT23.PureTomography.flatSamples t.2)) (fun _ => false)
          (Fin.natAdd (P.seedBits+m*b) j)
      rw [Fin.append_right]
      exact packClean t d q _ (hPostWorkRange j).1
        (fun ⟨i,H⟩ => Nat.not_lt_of_ge (H.symm ▸ (hPostWorkRange j).2) (hDormLt i))
        (outsidePost _ (hPostAll _))
  have noDormExtra (i : Fin whole) (h : N ≤ i.val) : i ∉ Set.range dorm := by
    rintro ⟨j,rfl⟩
    exact Nat.not_lt_of_ge h (hDormLt j)
  have packZero (t : S) (d : D) (q : QQ) (i : Fin whole)
      (hp : i ∈ Set.range allPost) (hn : i ∉ Set.range post) : packIn t d q i = false := by
    obtain ⟨hN,hS⟩ := hUnusedPost i hp hn
    exact packClean t d q i hS (noDormExtra _ hN) (outsidePost _ hp)
  have dstZero (t : S) (d : D) (q : QQ) (i : Fin (n*(a+1))) : packIn t d q (dst i) = false := by
    obtain ⟨j,hj⟩ := hDstPlace i
    exact packClean t d q _ (hj ▸ notPlaceSel j) (hj ▸ placeNoDorm j) (fun ⟨j,h⟩ => hDstQ i j h)
  let realWord (z : Qubits nPost) (i : Fin n) (k : Fin (a+1)) :=
    z (P.realWires (iota i) (k.cast ha))
  let imagWord (z : Qubits nPost) (i : Fin n) (k : Fin (a+1)) :=
    z (P.imagWires (iota i) (k.cast ha))
  let R (z : Qubits nPost) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i => fpVal (a+1) P.fractionalBits (realWord z i)
  let M (z : Qubits nPost) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i => fpVal (a+1) P.fractionalBits (imagWord z i)
  let chosen (z : Qubits nPost) (i : Fin n) (j : Fin (a+1)) : Bool :=
    if ‖M z‖ ≤ ‖R z‖ then realWord z i j.rev else imagWord z i j.rev
  let estimate (t : T) : Fin n → Qubits (a+1) := chosen t.2.2
  have estVal (z : Qubits nPost) :
      estimateVector P.fractionalBits (chosen z) = if ‖M z‖ ≤ ‖R z‖ then R z else M z := by
    by_cases h : ‖M z‖ ≤ ‖R z‖
    · simp only [estimateVector,chosen,h,if_pos,R]
      apply congrArg (WithLp.toLp 2)
      funext i
      apply congrArg (fpVal (a+1) P.fractionalBits)
      funext j
      change realWord z i j.rev.rev = realWord z i j
      rw [Fin.rev_rev]
    · simp only [estimateVector,chosen,h,if_false,M]
      apply congrArg (WithLp.toLp 2)
      funext i
      apply congrArg (fpVal (a+1) P.fractionalBits)
      funext j
      change imagWord z i j.rev.rev = imagWord z i j
      rw [Fin.rev_rev]
  have est_fp (t : T) : estimateVector P.fractionalBits (estimate t) =
      let r : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => readFp (P.realWires (iota i)) P.fractionalBits t.2.2
      let im : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => readFp (P.imagWires (iota i)) P.fractionalBits t.2.2
      if ‖im‖ ≤ ‖r‖ then r else im := by
    have H_R (z : Qubits nPost) : R z =
        WithLp.toLp 2 (fun i => readFp (P.realWires (iota i)) P.fractionalBits z) := by
      change WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
        (fun k => z (P.realWires (iota i) (k.cast ha)))) = _
      simp_rw [physical_fpVal_cast ha]
      rfl
    have H_M (z : Qubits nPost) : M z =
        WithLp.toLp 2 (fun i => readFp (P.imagWires (iota i)) P.fractionalBits z) := by
      change WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
        (fun k => z (P.imagWires (iota i) (k.cast ha)))) = _
      simp_rw [physical_fpVal_cast ha]
      rfl
    simpa only [estimate,H_R,H_M] using estVal t.2.2
  let orig (t : S) : Qubits nPost := P.input t.1 t.2
  let graph : S ↪ T := ⟨fun t => (t.1,t.2,postPerm (orig t)), by
    intro x y H
    exact Prod.ext (congrArg (fun t : T => t.1) H) (congrArg (fun t : T => t.2.1) H)⟩
  let origEmb : S ↪ Qubits nPost := ⟨orig,by
    rintro ⟨r,x⟩ ⟨r',x'⟩ he
    apply Prod.ext
    · funext i
      have E := congrFun he ((i.castAdd (m*b)).castAdd P.workspace)
      change Fin.append (Fin.append r (HKOT23.PureTomography.flatSamples x)) (fun _ => false)
          ((i.castAdd (m*b)).castAdd P.workspace) =
        Fin.append (Fin.append r' (HKOT23.PureTomography.flatSamples x')) (fun _ => false)
          ((i.castAdd (m*b)).castAdd P.workspace) at E
      rw [Fin.append_left,Fin.append_left,Fin.append_left,Fin.append_left] at E
      exact E
    · funext j i
      simpa [orig,HKOT23.PureTomography.input,HKOT23.PureTomography.flatSamples] using
        congrFun he ((Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.workspace)⟩
  have readOut (t : S) (d : D) (q : QQ) :
      (out t d q ∘ post = postPerm (orig t)) ∧
      (∀ j, j ∉ Set.range post → j ∉ Set.range work → j ∉ Set.range dst → j ≠ one →
        out t d q j = packIn t d q j) ∧
      (WithLp.toLp 2 fun i => fpVal (a+1) P.fractionalBits
        (fun k => out t d q (dst (finProdFinEquiv (i,k))))) =
        (if ‖M (postPerm (orig t))‖ ≤ ‖R (postPerm (orig t))‖ then R (postPerm (orig t)) else M (postPerm (orig t))) := by
    have H := hRCAct (packIn t d q)
      (packZero t d q _ hOneAll hOnePost) (packZero t d q _ hTempAll hTempPost)
      (fun i => packZero t d q _ (hAncAll i) (hAncPost i))
      (fun i => packZero t d q _ (hWorkAll i) (hWorkPost i))
      (dstZero t d q)
    simpa only [packPost,orig,out,R,M,realWord,imagWord] using H
  have dormNoPost (i : Fin (kd*s)) : dorm i ∉ Set.range post := by
    rintro ⟨j,hj⟩
    revert hj
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro H
        exact hDormNoSel i ⟨_,(hSeedRead j).symm.trans H⟩
      · intro H
        obtain ⟨⟨t,l⟩,rfl⟩ := finProdFinEquiv.surjective j
        exact hDormNoSel i ⟨_,(hSampleRead t l).symm.trans H⟩
    · intro H
      exact noDormExtra _ (hPostWorkRange j).2 ⟨i,H.symm⟩
  have dormReadOut (t : S) (d : D) (q : QQ) : out t d q ∘ dorm = d := by
    funext i
    have H : out t d q (dorm i) = packIn t d q (dorm i) :=
      (readOut t d q).2.1 _ (dormNoPost i)
        (fun H => by
          obtain ⟨j,hj⟩ := H
          exact noDormExtra _ (hUnusedPost _ (hWorkAll j) (hWorkPost j)).1 ⟨i,hj.symm⟩)
        (fun H => by
          obtain ⟨j,hj⟩ := H
          obtain ⟨l,Hl⟩ := hDstPlace j
          exact placeNoDorm l ⟨i,hj.symm.trans Hl.symm⟩)
        (fun h => noDormExtra _ (hUnusedPost _ hOneAll hOnePost).1 ⟨i,h⟩)
    exact H.trans (congrFun (readDorm t d q) i)
  have postNoPlace (i : Fin nPost) : post i ∉ Set.range place := by
    intro H
    exact disjoint _ _ H (hPostAll i) rfl
  have dormNoPlace (i : Fin (kd*s)) : dorm i ∉ Set.range place := by
    rintro ⟨j,H⟩
    exact placeNoDorm j ⟨i,H.symm⟩
  let q0 : QQ := (fun _ => false,fun _ => false,fun _ => false)
  obtain ⟨emb,hemb⟩ := retained_register_spectator_injection post dorm place postNoPlace dormNoPlace
    origEmb postPerm (fun t d => out t d q0)
    (fun t d => (readOut t d q0).1) (fun t d => dormReadOut t d q0)
  have packIndep (t : S) (d : D) (q q' : QQ) (i : Fin whole) (hi : i ∉ locked) :
      packIn t d q i = packIn t d q' i := by
    by_cases he : i ∈ Set.range sel
    · obtain ⟨j,rfl⟩ := he
      exact (congrFun (readSel t d q) j).trans (congrFun (readSel t d q') j).symm
    by_cases hd : i ∈ Set.range dorm
    · obtain ⟨j,rfl⟩ := hd
      exact (congrFun (readDorm t d q) j).trans (congrFun (readDorm t d q') j).symm
    rw [packClean t d q i he hd hi,packClean t d q' i he hd hi]
  have outSpect (t : S) (d : D) (q : QQ) (i : {l : Fin whole // l ∉ Set.range place}) :
      out t d q i.1 = emb (t,d) i := by
    rw [hemb]
    exact hIndependent _ _ (fun j hj => packIndep t d q q0 j hj) i.1 (noPlaceQuery _ i.2)
  have outData (t : S) (d : D) (examples : QQ) :
      let y := out t d examples
      ((split n q a) (y ∘ place)).1 = estimateBits (estimate (graph t)) := by
    intro y
    have HX := hSplit y
    let xOut : Fin n → Qubits (a+1) := fun i j => y (dst (finProdFinEquiv (i,j.rev)))
    have hX : estimateVector P.fractionalBits xOut = estimateVector P.fractionalBits (estimate (graph t)) := by
      exact (HX.2.2 P.fractionalBits).trans ((readOut t d examples).2.2.trans ((estVal _).symm))
    have hEq : xOut = estimate (graph t) := estimate_vector_injective n a P.fractionalBits hX
    rw [← hEq]
    apply HX.1.mpr
    intro d' Hd
    let j := place (code n q a (.inl d'))
    have hJ : j ∈ Set.range place := ⟨_,rfl⟩
    have hNoPost : j ∉ Set.range post := by
      rintro ⟨i,hi⟩
      exact disjoint _ _ hJ (hPostAll i) hi.symm
    have hNoWork : j ∉ Set.range work := by
      rintro ⟨i,hi⟩
      exact disjoint _ _ hJ (hWorkAll i) hi.symm
    have hNoOne : j ≠ one := disjoint _ _ hJ hOneAll
    have he := (readOut t d examples).2.1 j hNoPost hNoWork (hIdleDst d' Hd) hNoOne
    change out t d examples j = false
    rw [he]
    exact packClean t d examples j (notPlaceSel _) (placeNoDorm _) (fun ⟨i,H⟩ => hIdleQ d' i H)
  have outQuery (t : S) (d : D) (examples : QQ) : ((split n q a) (out t d examples ∘ place)).2 = examples := by
    rw [(hSplit (out t d examples)).2.1]
    have H (j : Fin 3) : out t d examples ∘ Q j = readEx examples j := by
      funext i
      exact (hLocked _ _ ⟨j,i,rfl⟩).trans (congrFun (readQuery t d examples j) i)
    simp [H,readEx]
  obtain ⟨splitPhys,hSp₁,hSp₂,hSpUnique⟩ := split_around_physical_register place
  let qout := splitPhys.trans ((Equiv.refl G).prodCongr (split n q a))
  have geometry (t : S) (d : D) (examples : QQ) :
      qout (out t d examples) = (emb (t,d),(estimateBits (estimate (graph t)),examples)) := by
    apply Prod.ext
    · exact funext (fun i => (hSp₁ _ i).trans (outSpect t d examples i))
    · change (split n q a) (splitPhys (out t d examples)).2 = _
      rw [hSp₂]
      exact Prod.ext (outData t d examples) (outQuery t d examples)
  let prob : T → ℝ := fun t =>
    (Fintype.card (Qubits P.seedBits):ℝ)⁻¹ *
    (∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ (u w).ofLp) (t.2.1 j))) *
    Complex.normSq (P.post.unitary t.2.2 (P.input t.1 t.2.1))
  have postMat (x y : Qubits nPost) : P.post.unitary y x = if y=postPerm x then 1 else 0 := by
    have E := congrFun (congrArg WithLp.ofLp (hPostPerm x)) y
    change act P.post.unitary (ket x) y = ket (postPerm x) y at E
    rw [physical_ket_entry] at E
    simpa [ket,PiLp.single_apply,eq_comm] using E
  have probIn (t : S) : prob (graph t) = Complex.normSq (born t) := by
    change _ = Complex.normSq (c*(∏ j, act (P.basisCircuit t.1 j).unitary (u w) (t.2 j)))
    rw [Complex.normSq_mul,hCnorm,map_prod]
    change ((Fintype.card (Qubits P.seedBits):ℝ)⁻¹ *
      (∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ (u w).ofLp) (t.2 j)))) *
      Complex.normSq (P.post.unitary (postPerm (orig t)) (orig t)) = _
    rw [postMat,if_pos rfl,Complex.normSq_one,mul_one]
    rfl
  have probOut (t : T) (H : t ∉ Set.range graph) : prob t=0 := by
    have HE : t.2.2 ≠ postPerm (P.input t.1 t.2.1) := by
      intro he
      apply H
      exact ⟨(t.1,t.2.1),Prod.ext rfl (Prod.ext rfl he.symm)⟩
    simp [prob,postMat,HE]
  have normD : ∑ d : D, Complex.normSq (dormant d) = 1 := by
    let e : D ≃ (Fin kd → Qubits s) :=
      { toFun := splitReg kd s
        invFun := flatReg kd s
        left_inv := by
          intro z
          funext i
          change z (finProdFinEquiv (finProdFinEquiv.symm i)) = z i
          rw [Equiv.apply_symm_apply]
        right_inv := by intro z; funext i j; simp [flatReg,splitReg] }
    calc
      _ = ∑ z : Fin kd → Qubits s, Complex.normSq (∏ j, dirAmp s w (z j)) :=
        Fintype.sum_equiv e _ _ (by intro i; rfl)
      _ = 1 := hActDir.2.1
  obtain ⟨label,amp,hProb,hAmp⟩ :=
    pre_orientation_output_law_from_basis_action emb graph (estimateBits ∘ estimate) born dormant Eamp prob
      normD probIn probOut qout π packIn before preIn preZero geometry
  refine ⟨estimate,label,amp,est_fp,hProb,?_⟩
  intro eqv h₂ h₁
  have H := hSpUnique eqv h₁ h₂
  subst eqv
  intro V ψ' g i
  have Hq : qout.symm (g,((split n q a) i).1,((split n q a) i).2) = splitPhys.symm (g,i) := by
    simp [qout]
  have hA := hAmp g ((split n q a) i).1 ((split n q a) i).2
  rw [Hq] at hA
  change act (pp.unitary*cq.unitary (fun _ => U)) ψ (splitPhys.symm (g,i)) = _
  rw [physical_action_mul,reversible_amplitude_pullback pp.unitary π hπ]
  exact hA
