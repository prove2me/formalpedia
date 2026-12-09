-- Prove2me | solution 1 for PPSLattice.GarbRows.prepareReplay_real_exact
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T03:03:18.422084+00:00
-- url     : https://prove2.me/submissions/c671121c-a49b-438f-a26c-faa96d813615

import Mathlib
import Definitions.hex_39.hex_2e.Def_PPSLattice_UniformPRF
import Definitions.hex_52.hex_95.Def_PPSLattice_PointAndPermuteIdealChallenge
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_50.hex_1e.Def_PPSLattice_PointAndPermuteNativeReplay
import Definitions.hex_95.hex_b3.Def_PPSLattice_PointAndPermuteMarkedReplay
import Theorems.hex_b3.hex_41.Thm_PPSLattice_pointAndPermute_cellChallenge_endpoints
import Theorems.hex_98.hex_6f.Thm_PPSLattice_GarbRows_oracleChallengeWord_ideal_marked_row
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_eb.hex_c4.Def_PPSLattice_circSize
import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
import Definitions.hex_04.hex_89.Def_PPSLattice_decGMove
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_91.hex_2f.Def_RestrictedDec_Adversary
import Definitions.hex_89.hex_d7.Def_RestrictedDec_Circuit

section FILE_GarbFixedTopology

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

@[simp] theorem run_nil (w : Str) : run w [] = w := rfl
@[simp] theorem run_cons (w : Str) (g : Gate) (gs : List Gate) :
    run w (g::gs) = run (step w g) gs := rfl

@[simp] theorem run_append (w : Str) (gs hs : List Gate) :
    run w (gs ++ hs) = run (run w gs) hs := by simp [run, List.foldl_append]

@[simp] theorem step_length (w : Str) (g : Gate) : (step w g).length = w.length+1 := by
  simp [step]

@[simp] theorem run_length (w : Str) (gs : List Gate) :
    (run w gs).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp only [run_cons, ih, step_length, List.length_cons]; omega

theorem getD_step_of_lt (w : Str) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (step w g).getD i false = w.getD i false := by
  simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_run_of_lt (w : Str) (gs : List Gate) (i : ℕ) (hi : i < w.length) :
    (run w gs).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [run_cons, ih _ (by simpa using Nat.lt_succ_of_lt hi), getD_step_of_lt _ _ _ hi]

@[simp] theorem length_selectSteps (base : ℕ) (ws : List ℕ) (i : Option ℕ) :
    (selectSteps base ws i).length = ws.length := by
  induction ws generalizing base i with
  | nil => rfl
  | cons w ws ih => simp [selectSteps, ih]

theorem shape_selectSteps (base : ℕ) (ws : List ℕ) (i j : Option ℕ) :
    shape (selectSteps base ws i) = shape (selectSteps base ws j) := by
  induction ws generalizing base i j with
  | nil => rfl
  | cons w ws ih =>
    change (w,base) :: shape (selectSteps (base+1) ws (advance i)) =
      (w,base) :: shape (selectSteps (base+1) ws (advance j))
    rw [ih]

@[simp] theorem length_select (base : ℕ) (ws : List ℕ) (i : ℕ) :
    (select base ws i).length = ws.length+1 := by simp [select]

theorem shape_select (base : ℕ) (ws : List ℕ) (i j : ℕ) :
    shape (select base ws i) = shape (select base ws j) := by
  change (0,0) :: shape (selectSteps base ws (some i)) =
    (0,0) :: shape (selectSteps base ws (some j))
  rw [shape_selectSteps base ws (some i) (some j)]

end PPSLattice.FixedTopology

end FILE_GarbFixedTopology

section FILE_GarbFixedCompiler

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

@[simp] theorem shape_append (gs hs : List Gate) : shape (gs ++ hs) = shape gs ++ shape hs := by
  simp [shape]

@[simp] theorem length_compileGate (base : ℕ) (ws : List ℕ) (g : Option (ℕ × ℕ)) :
    (compileGate base ws g).length = 2*(ws.length+1)+1 := by
  simp only [compileGate, List.length_append, length_select, List.length_cons, List.length_nil]
  omega

theorem shape_compileGate (base : ℕ) (ws : List ℕ) (g g' : Option (ℕ × ℕ)) :
    shape (compileGate base ws g) = shape (compileGate base ws g') := by
  unfold compileGate
  simp only [shape, List.map_append, List.map_cons, List.map_nil]
  change (shape (select base ws (g.getD (0,0)).1) ++
    shape (select (base+ws.length+1) ws (g.getD (0,0)).2)) ++ _ =
    (shape (select base ws (g'.getD (0,0)).1) ++
    shape (select (base+ws.length+1) ws (g'.getD (0,0)).2)) ++ _
  rw [shape_select base ws (g.getD (0,0)).1 (g'.getD (0,0)).1,
    shape_select (base+ws.length+1) ws (g.getD (0,0)).2 (g'.getD (0,0)).2]

theorem shape_compileGates (base : ℕ) (ws : List ℕ) (gs hs : List (Option (ℕ × ℕ)))
    (h : gs.length = hs.length) :
    (shape (compileGates base ws gs).1, (compileGates base ws gs).2) =
      (shape (compileGates base ws hs).1, (compileGates base ws hs).2) := by
  induction gs generalizing base ws hs with
  | nil => cases hs <;> simp_all
  | cons g gs ih =>
    cases hs with
    | nil => simp at h
    | cons j js =>
      let k := nextWire base ws
      have ch := ih (k+1) (ws ++ [k]) js (by simpa using h)
      have hl := congrArg Prod.fst ch
      have hr := congrArg Prod.snd ch
      dsimp only at hl hr
      simp only [compileGates, shape_append]
      rw [shape_compileGate base ws g j, hl, hr]

@[simp] theorem compileGates_wires_size (base : ℕ) (ws : List ℕ) (gs : List (Option (ℕ × ℕ))) :
    (compileGates base ws gs).2.length = ws.length+gs.length := by
  induction gs generalizing base ws with
  | nil => simp [compileGates]
  | cons g gs ih => simp only [compileGates, ih, List.length_append, List.length_cons, List.length_nil]; omega

@[simp] theorem compileOutputs_size (base : ℕ) (ws js : List ℕ) :
    (compileOutputs base ws js).1.length = (ws.length+1)*js.length := by
  induction js generalizing base with
  | nil => simp [compileOutputs]
  | cons j js ih =>
    simp only [compileOutputs, List.length_append, length_select, ih, List.length_cons,
      Nat.mul_add, Nat.mul_one]
    omega

end PPSLattice.FixedTopology

end FILE_GarbFixedCompiler

section FILE_GarbTopologyReduction

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

@[simp] private theorem padded_length (s : ℕ) (gs : List (ℕ × ℕ)) :
    (padded s gs).length = s := by
  simp only [padded, List.length_append, List.length_map, List.length_take, List.length_replicate]
  omega

theorem compile_gateCount (ell s : ℕ) (C : RestrictedDec.Circuit) :
    (compile ell s C).1.length = baseGateCount ell s + (ell+s+1)*C.outs.length := by
  let g := compileGates ell (List.range ell) (padded s C.gates)
  let g0 := compileGates ell (List.range ell) (padded s [])
  have h : shape g.1 = shape g0.1 :=
    congrArg Prod.fst (shape_compileGates ell (List.range ell) (padded s C.gates) (padded s []) (by simp))
  have hg : g.1.length = g0.1.length := by simpa [shape] using congrArg List.length h
  have hlen : g.2.length = ell+s := by simp [g]
  change (g.1 ++ (compileOutputs (ell+g.1.length) g.2 C.outs).1).length =
    (g0.1 ++ []).length + (ell+s+1)*C.outs.length
  rw [List.length_append, compileOutputs_size, hlen, hg, List.append_nil]

end PPSLattice.FixedTopology

end FILE_GarbTopologyReduction

section FILE_GarbTopologyScope

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

theorem wellScoped_append (base : ℕ) (gs hs : List Gate) :
    WellScoped base (gs++hs) ↔ WellScoped base gs ∧ WellScoped (base+gs.length) hs := by
  induction gs generalizing base with
  | nil => simp [WellScoped]
  | cons g gs ih =>
    simp only [List.cons_append, WellScoped, ih, List.length_cons]
    rw [show base+1+gs.length = base+(gs.length+1) by omega]
    tauto

theorem scoped_selectSteps (base : ℕ) (ws : List ℕ) (i : Option ℕ)
    (hw : ∀ j ∈ ws, j < base+1) :
    WellScoped (base+1) (selectSteps base ws i) := by
  induction ws generalizing base i with
  | nil => trivial
  | cons j js ih =>
    refine ⟨hw j (by simp), Nat.lt_succ_self base, ih (base+1) (advance i) ?_⟩
    intro k hk
    exact Nat.lt_succ_of_lt (hw k (by simp [hk]))

theorem scoped_select (base : ℕ) (ws : List ℕ) (i : ℕ) (hb : 0 < base)
    (hw : ∀ j ∈ ws, j < base) : WellScoped base (select base ws i) := by
  refine ⟨hb, hb, scoped_selectSteps base ws (some i) ?_⟩
  intro j hj
  exact Nat.lt_succ_of_lt (hw j hj)

theorem scoped_compileGate (base : ℕ) (ws : List ℕ) (g : Option (ℕ × ℕ)) (hb : 0 < base)
    (hw : ∀ j ∈ ws, j < base) : WellScoped base (compileGate base ws g) := by
  simp only [compileGate, wellScoped_append, List.length_append, length_select]
  refine ⟨⟨scoped_select _ _ _ hb hw, ?_⟩, ?_⟩
  · rw [show base+(ws.length+1) = base+ws.length+1 by omega]
    apply scoped_select _ _ _ (by omega)
    intro j hj
    have h := hw j hj
    omega
  · change (base+ws.length < base+((ws.length+1)+(ws.length+1))) ∧
      (base+ws.length+1+ws.length < base+((ws.length+1)+(ws.length+1))) ∧ True
    exact ⟨by omega, by omega, trivial⟩

theorem scoped_compileGates (base : ℕ) (ws : List ℕ) (gs : List (Option (ℕ × ℕ)))
    (hb : 0 < base) (hw : ∀ j ∈ ws, j < base) :
    WellScoped base (compileGates base ws gs).1 ∧
      ∀ j ∈ (compileGates base ws gs).2, j < base + (compileGates base ws gs).1.length := by
  induction gs generalizing base ws with
  | nil => simpa [compileGates, WellScoped] using hw
  | cons g gs ih =>
    let k := nextWire base ws
    have hlen : base + (compileGate base ws g).length = k+1 := by
      simp [k,nextWire]
      omega
    have hk (i : ℕ) (hi : i ∈ ws ++ [k]) : i < k+1 := by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · have h := hw i hi
        simp only [k, nextWire]
        omega
      · omega
    obtain ⟨ht, htws⟩ := ih (k+1) (ws ++ [k]) (by omega) hk
    change WellScoped base ((compileGate base ws g) ++ (compileGates (k+1) (ws++[k]) gs).1) ∧ _
    simp only [compileGates, wellScoped_append, List.length_append, ← Nat.add_assoc, hlen]
    exact ⟨⟨scoped_compileGate base ws g hb hw, ht⟩, htws⟩

theorem scoped_compileOutputs (base : ℕ) (ws js : List ℕ) (hb : 0 < base)
    (hw : ∀ j ∈ ws, j < base) :
    WellScoped base (compileOutputs base ws js).1 ∧
      ∀ j ∈ (compileOutputs base ws js).2, j < base+(compileOutputs base ws js).1.length := by
  induction js generalizing base with
  | nil => simp [compileOutputs, WellScoped]
  | cons j js ih =>
    let k := base+ws.length
    have hlen : base+(select base ws j).length = k+1 := by simp [k, Nat.add_assoc]
    have hk (i : ℕ) (hi : i ∈ ws) : i < k+1 := by
      have h := hw i hi
      omega
    obtain ⟨ht, htws⟩ := ih (k+1) (by omega) hk
    change WellScoped base (select base ws j ++ (compileOutputs (k+1) ws js).1) ∧
      ∀ i ∈ k :: (compileOutputs (k+1) ws js).2,
      i < base+(select base ws j ++ (compileOutputs (k+1) ws js).1).length
    simp only [wellScoped_append, List.length_append, ← Nat.add_assoc, hlen]
    refine ⟨⟨scoped_select base ws j hb hw, ht⟩, ?_⟩
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · omega
    · exact htws i hi

/-- The compiler's gate and output indices are valid for the WW24 straight-line model. -/
theorem compile_wellScoped (ell s : ℕ) (C : RestrictedDec.Circuit) (he : 0 < ell) :
    WellScoped ell (compile ell s C).1 ∧
      ∀ j ∈ (compile ell s C).2, j < ell+(compile ell s C).1.length := by
  unfold compile
  let g := compileGates ell (List.range ell) (padded s C.gates)
  let m := ell + g.1.length
  let outs := compileOutputs m g.2 C.outs
  have hg : WellScoped ell g.1 ∧ ∀ j ∈ g.2, j < m :=
    scoped_compileGates ell _ _ he (by simp)
  have hm : 0 < m := by omega
  obtain ⟨houts, houtws⟩ := scoped_compileOutputs m g.2 C.outs hm hg.2
  change WellScoped ell (g.1 ++ outs.1) ∧ ∀ j ∈ outs.2, j < ell+(g.1 ++ outs.1).length
  simp only [wellScoped_append, List.length_append, ← Nat.add_assoc]
  exact ⟨⟨hg.1,houts⟩,houtws⟩

end PPSLattice.FixedTopology

end FILE_GarbTopologyScope

section FILE_GarbClosedTopology

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace PPSLattice.FixedTopology

theorem gateStart_succ (base ell j : ℕ) :
    gateStart base ell (j+1) = gateOutput base ell j+1 := by
  simp only [gateOutput, gateStart]
  ring

def slots (base : ℕ) (init : List ℕ) (j : ℕ) : List ℕ :=
  init ++ (List.range j).map (gateOutput base init.length)

@[simp] theorem slots_zero (base : ℕ) (init : List ℕ) : slots base init 0 = init := by
  simp [slots]

@[simp] theorem slots_length (base : ℕ) (init : List ℕ) (j : ℕ) :
    (slots base init j).length = init.length+j := by simp [slots]

theorem slots_succ (base : ℕ) (init : List ℕ) (j : ℕ) :
    slots base init (j+1) = slots base init j ++ [gateOutput base init.length j] := by
  simp [slots, List.range_succ, List.append_assoc]

theorem compileGates_closedForm (base : ℕ) (init : List ℕ) (j : ℕ) (raw : List (Option (ℕ × ℕ))) :
    compileGates (gateStart base init.length j) (slots base init j) raw =
      ((raw.mapIdx (fun k g =>
          compileGate (gateStart base init.length (j+k)) (slots base init (j+k)) g)).flatten,
        slots base init (j+raw.length)) := by
  induction raw generalizing j with
  | nil => simp [compileGates]
  | cons g gs ih =>
    have hk : nextWire (gateStart base init.length j) (slots base init j) =
        gateOutput base init.length j := by simp [nextWire, gateOutput]
    simp only [compileGates, hk, ← gateStart_succ, ← slots_succ, ih, List.mapIdx_cons,
      List.flatten_cons, List.length_cons, Nat.add_zero]
    rw [show j+(gs.length+1) = j+1+gs.length by omega]
    have he (k : ℕ) : j+1+k = j+(k+1) := by omega
    simp only [he]

/-- The generated topology's size is available without constructing the gate list. -/
theorem length_compileGates_exact (base : ℕ) (init : List ℕ) (j : ℕ) (raw : List (Option (ℕ × ℕ))) :
    (compileGates (gateStart base init.length j) (slots base init j) raw).1.length =
      gateStart base init.length (j+raw.length) - gateStart base init.length j := by
  induction raw generalizing j with
  | nil => simp [compileGates]
  | cons g gs ih =>
    have hk : nextWire (gateStart base init.length j) (slots base init j) =
        gateOutput base init.length j := by simp [nextWire, gateOutput]
    simp only [compileGates, hk, ← gateStart_succ, ← slots_succ, List.length_append,
      length_compileGate, slots_length, ih, List.length_cons]
    rw [show j+(gs.length+1) = j+1+gs.length by omega]
    have h := gateStart_succ base init.length j
    simp only [gateOutput] at h
    have hmono : gateStart base init.length (j+1) ≤ gateStart base init.length (j+1+gs.length) := by
      simp only [gateStart]
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
    omega

theorem compileOutputs_closedForm (base : ℕ) (ws js : List ℕ) (j : ℕ) :
    compileOutputs (base+j*(ws.length+1)) ws js =
      ((js.mapIdx (fun i out => select (base+(j+i)*(ws.length+1)) ws out)).flatten,
        (List.range js.length).map (fun i => base+(j+i)*(ws.length+1)+ws.length)) := by
  induction js generalizing j with
  | nil => rfl
  | cons o os ih =>
    have h : base+j*(ws.length+1)+ws.length+1 = base+(j+1)*(ws.length+1) := by ring
    simp only [compileOutputs, h, ih, List.mapIdx_cons, List.flatten_cons, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    have haa (i : ℕ) :
        base+(j+(i+1))*(ws.length+1)+ws.length = base+(j+1+i)*(ws.length+1)+ws.length := by
      rw [show j+(i+1)=j+1+i by omega]
    have he (i : ℕ) : j+(i+1)=j+1+i := by omega
    have hfun :
        (fun i out => select (base+(j+(i+1))*(ws.length+1)) ws out) =
        (fun i out => select (base+(j+1+i)*(ws.length+1)) ws out) := by
      funext i out
      rw [he i]
    have hpos :
        (fun i => base+(j+i)*(ws.length+1)+ws.length) ∘ Nat.succ =
        (fun i => base+(j+1+i)*(ws.length+1)+ws.length) := by
      funext i
      exact haa i
    rw [hfun,hpos]

theorem baseGateCount_closedForm (ell s : ℕ) :
    baseGateCount ell s = s*(2*ell+s+2) := by
  have h := length_compileGates_exact ell (List.range ell) 0 (padded s [])
  rw [show (padded s ([] : List (ℕ × ℕ))).length = s by simp [padded]] at h
  simp only [List.length_range, slots_zero, gateStart, Nat.zero_mul, Nat.add_zero,
    Nat.zero_add, Nat.add_sub_cancel_left] at h
  simpa [baseGateCount, compile, compileOutputs] using h

end PPSLattice.FixedTopology

end FILE_GarbClosedTopology

section FILE_UniformCoinLaws

set_option autoImplicit false

namespace PPSLattice
namespace UniformCoins

/-- Reindexing a finite uniform sample by an equivalence preserves uniformity. -/
theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, ← Fintype.card_congr e]
  rw [tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFintype_apply]
  · intro a ha
    have hb : b ≠ e a := by
      intro h
      exact ha ((e.eq_symm_apply).mpr h.symm)
    simp [hb]

/-- Two independent finite uniform samples are jointly uniform. -/
theorem prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (a, ·)) =
      PMF.uniformOfFintype (α × β) := by
  classical
  ext p
  rw [PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply, tsum_eq_single p.2]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]
    · intro b hb
      simp [Prod.ext_iff, Ne.symm hb]
  · intro a ha
    have hz : (PMF.map (a, ·) (PMF.uniformOfFintype β)) p = 0 := by
      rw [PMF.map_apply]
      simp [Prod.ext_iff, Ne.symm ha]
    simp [hz]

/-- A projection of a uniformly sampled finite product is uniform. -/
theorem map_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  rw [← prod]
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.bind_pure]

/-- Restricting a uniformly sampled Boolean word to its first `a` positions is exactly uniform. -/
theorem map_prefix (a b : ℕ) :
    (PMF.uniformOfFintype (Fin (a+b) → Bool)).map (fun w (i : Fin a) => w (Fin.castAdd b i)) =
      PMF.uniformOfFintype (Fin a → Bool) := by
  let e₁ : (Fin (a+b) → Bool) ≃ (Fin a ⊕ Fin b → Bool) := Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)
  let e₂ : (Fin a ⊕ Fin b → Bool) ≃ ((Fin a → Bool) × (Fin b → Bool)) := Equiv.sumArrowEquivProdArrow _ _ _
  let e := e₁.trans e₂
  have he : (Prod.fst ∘ e) = (fun w (i : Fin a) => w (Fin.castAdd b i)) := rfl
  rw [← he, ← PMF.map_comp, map_equiv, map_fst]

end UniformCoins
end PPSLattice

end FILE_UniformCoinLaws

section FILE_FigureCodecs

set_option autoImplicit false
open QAlgorithms.Complexity

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

end PPSLattice

end FILE_FigureCodecs

section FILE_GarbRealGate

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[simp] theorem wireLabel_seed {n : ℕ} (K : WireKeys n) (b : Bool) :
    seed (wireLabel K b) = K.key b := by
  funext i
  simp [seed, wireLabel]

@[simp] theorem wireLabel_color {n : ℕ} (K : WireKeys n) (b : Bool) :
    color (wireLabel K b) = xor b K.flip := by simp [color, wireLabel]

end PPSLattice.GarbRows

end FILE_GarbRealGate

section FILE_GarbSerialization

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity PPSLattice.UniformCoins

namespace PPSLattice.GarbRows

private def splitWord (a b : ℕ) :
    Label (a+b) ≃ Label a × Label b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem uniformDist_bind_append (a b : ℕ) :
    ((AvgPHETH.uniformDist a).bind fun x => (AvgPHETH.uniformDist b).map (x ++ ·)) =
      AvgPHETH.uniformDist (a+b) := by
  let q := fun p : Label a × Label b => List.ofFn p.1 ++ List.ofFn p.2
  have he (w : Label (a+b)) : List.ofFn w = q (splitWord a b w) := List.ofFn_add
  simp only [AvgPHETH.uniformDist]
  conv_rhs => arg 1; ext w; rw [he]
  change _ = (PMF.uniformOfFintype (Label (a+b))).map (q ∘ splitWord a b)
  rw [← PMF.map_comp, UniformCoins.map_equiv, ← UniformCoins.prod, PMF.map_bind]
  simp [q, PMF.map, PMF.bind_bind]

private theorem rowToFin_val (r : Row) : (rowToFin r).val = rowNumber r := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> rfl

def tableIndex {n : ℕ} (r : Row) (k : Fin n) : Fin (4*n) := finProdFinEquiv (rowToFin r,k)

@[simp] theorem tableIndex_val {n : ℕ} (r : Row) (k : Fin n) :
    (tableIndex r k).val = k.val+n*rowNumber r := by
  simp [tableIndex,finProdFinEquiv,rowToFin_val]

theorem tableBits_symm_index {n : ℕ} (w : Label (4*n)) (r : Row) (k : Fin n) :
    (tableBits n).symm w r k = w (tableIndex r k) := rfl

theorem tableWord_rows {n : ℕ} (T : Table n) :
    tableWord T = rows.flatMap (fun r => List.ofFn (T r)) := by
  unfold tableWord rows
  rw [List.ofFn_mul]
  simp only [List.flatMap_def,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h := tableBits_symm_index (tableBits n T) (rowToFin.symm i) j
  rw [Equiv.symm_apply_apply,tableIndex,Equiv.apply_symm_apply] at h
  convert h.symm using 2
  apply Fin.ext
  simp [finProdFinEquiv]
  ring

end PPSLattice.GarbRows

end FILE_GarbSerialization

section FILE_GarbBitEval

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[simp] theorem readLabel_ofFn_append {n : ℕ} (x : Label n) (rest : Str) :
    readLabel n (List.ofFn x ++ rest) = x := by
  funext i
  have hi : i.val < (List.ofFn x).length := by simp
  simp [readLabel, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem compiledOuts_length (ell s : ℕ) (C : RestrictedDec.Circuit) :
    (FixedTopology.compile ell s C).2.length = C.outs.length := by
  have h (base : ℕ) (ws os : List ℕ) : (FixedTopology.compileOutputs base ws os).2.length = os.length := by
    induction os generalizing base with
    | nil => rfl
    | cons o os ih => simp [FixedTopology.compileOutputs, ih]
  exact h _ _ _

end PPSLattice.GarbRows

end FILE_GarbBitEval

section FILE_TimedLists

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

theorem boundedRange_of_le (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    boundedRange clock n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left h]

theorem boundedReplicate_of_le (clock : Str) (n : ℕ) (b : Bool) (h : n ≤ clock.length) :
    boundedReplicate clock n b = List.replicate n b := by
  simp [boundedReplicate, List.map_const', Nat.min_eq_left h]

end PPSLattice

end FILE_TimedLists

section FILE_StaticSize

set_option autoImplicit false
open QAlgorithms.Complexity

namespace BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

theorem decNat_le_length (w : Str) : decNat w ≤ w.length := by
  unfold decNat
  exact List.Sublist.length_le (List.takeWhile_sublist (l := w) id)

end BeyondDS

namespace PPSLattice

end PPSLattice

end FILE_StaticSize

section FILE_NativeSamplerBridge

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace UniformCoins

theorem map_prefix_of_le {n m : ℕ} (h : n ≤ m) :
    (PMF.uniformOfFintype (Fin m → Bool)).map (fun c (i : Fin n) => c (Fin.castLE h i)) =
      PMF.uniformOfFintype (Fin n → Bool) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact map_prefix n k

theorem ofFn_take_prefix {n m : ℕ} (h : n ≤ m) (c : Fin m → Bool) :
    (List.ofFn c).take n = List.ofFn (fun i : Fin n => c (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    simp

end UniformCoins

end PPSLattice

end FILE_NativeSamplerBridge

section FILE_GarbInitialRuntime

set_option autoImplicit false
set_option maxHeartbeats 800000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.GarbRows

theorem nativeWire_exact (nField raw : Str) (j : ℕ) (b : Bool) :
    nativeWire nField raw j b =
      List.ofFn (wireLabel (rawKey (BeyondDS.decNat nField) raw j) b) := by
  let n := BeyondDS.decNat nField
  let K := rawKey n raw j
  have h : List.ofFn (wireLabel K b) = List.ofFn (K.key b) ++ [xor b K.flip] := by
    rw [List.ofFn_add]
    congr 1
    · apply congrArg List.ofFn
      funext i
      rw [show (i.castLE (Nat.le_add_right n 1) : Fin (n+1)) = i.castSucc from Fin.ext rfl]
      apply Fin.lastCases_castSucc
    · apply List.ext_getElem
      · simp
      · intro i hi hi'
        have hzero : i = 0 := by
          simp at hi'
          omega
        subst i
        have hfin : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext rfl
        simp [wireLabel,hfin]
  rw [nativeWire, boundedRange_of_le _ _ (BeyondDS.decNat_le_length nField), h]
  congr 1
  apply List.ext_getElem
  · simp [n]
  · intro k hk hk'
    simp [K, rawKey, n]

end PPSLattice.GarbRows

end FILE_GarbInitialRuntime

section FILE_GarbNativeTopology

set_option autoImplicit false
set_option maxHeartbeats 800000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

private theorem selectSteps_index (base : ℕ) (ws : List ℕ) (i : Option ℕ) :
    selectSteps base ws i =
      ws.mapIdx (fun j wire => ⟨wire,base+j,fun a b => if i = some j then a else b⟩) := by
  induction ws generalizing base i with
  | nil => rfl
  | cons w ws ih =>
    have h (k : ℕ) : advance i = some k ↔ i = some (k+1) := by
      cases i with
      | none => simp [advance]
      | some j => cases j <;> simp [advance]
    simp only [selectSteps, List.mapIdx_cons, Nat.add_zero, ih]
    rw [show (fun j wire => (⟨wire,base+1+j,fun a b => if advance i = some j then a else b⟩ : Gate)) =
      (fun j wire => ⟨wire,base+(j+1),fun a b => if i = some (j+1) then a else b⟩) by
        funext j wire
        simp [h,Nat.add_right_comm, Nat.add_assoc]]

theorem nativeSelect_exact (base : ℕ) (ws : List ℕ) (out : ℕ) :
    (nativeSelect base ws out).map interpret = select base ws out := by
  rw [nativeSelect, List.map_cons, select, selectSteps_index]
  congr 1
  have h (j w : ℕ) :
      interpret (w,base+j,if out = j then 1 else 2) =
        (⟨w,base+j,fun a b => if some out = some j then a else b⟩ : Gate) := by
    by_cases he : out = j <;> simp [interpret, he]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_mapIdx]
    exact h _ _

theorem nativeBlock_exact (base : ℕ) (ws : List ℕ) (g : Option (ℕ × ℕ)) :
    (nativeBlock base ws (g.getD (0,0)) g.isSome).map interpret = compileGate base ws g := by
  cases g <;> simp [nativeBlock, compileGate, nativeSelect_exact, interpret]

theorem nativeSlots_exact (clock : Str) (ell j : ℕ) (he : ell ≤ clock.length) (hj : j ≤ clock.length) :
    nativeSlots clock ell j = slots ell (List.range ell) j := by
  simp [nativeSlots, slots, boundedRange_of_le _ _ he, boundedRange_of_le _ _ hj]

private theorem mapIdx_getD {α β : Type} (f : ℕ → α → β) (xs : List α) (d : α) :
    xs.mapIdx f = (List.range xs.length).map (fun i => f i (xs.getD i d)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < xs.length := by simpa using hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem padded_length' (s : ℕ) (gs : List (ℕ × ℕ)) :
    (padded s gs).length = s := by
  simp only [padded, List.length_append, List.length_map, List.length_take, List.length_replicate]
  omega

private theorem padded_getD (s : ℕ) (gs : List (ℕ × ℕ)) (j : ℕ) (hj : j < s) :
    (padded s gs).getD j none = if j < gs.length then some (gs.getD j (0,0)) else none := by
  unfold padded
  by_cases h : j < gs.length
  · have hh : j < ((gs.take s).map some).length := by simp [hj,h]
    rw [if_pos h, List.getD_eq_getElem?_getD, List.getElem?_append_left hh]
    simp only [List.getElem?_map, List.getElem?_take_of_lt hj, List.getElem?_eq_getElem h,
      Option.map_some, Option.getD_some, List.getD_eq_getElem _ _ h]
  · have hh : ((gs.take s).map some).length ≤ j := by
      simp only [List.length_map,List.length_take]
      omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hh,
      List.getElem?_replicate, h, if_false]
    split <;> rfl

private theorem gateStart_zero (base ell : ℕ) : gateStart base ell 0 = base := by
  simp [gateStart]

private theorem map_mapIdx_eq {α β γ : Type} (g : β → γ) (f : ℕ → α → β) (xs : List α) :
    (xs.mapIdx f).map g = xs.mapIdx (fun i x => g (f i x)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- The bounded native planner has exactly the same gate tables and output wire indices
as the fixed-topology compiler on the encoded public size parameters. -/
theorem nativePlan_exact (clock : Str) (ell s : ℕ) (C : RestrictedDec.Circuit)
    (he : ell ≤ clock.length) (hs : s ≤ clock.length) :
    let p := nativePlan clock ell s C.gates C.outs
    (p.1.map interpret,p.2) = compile ell s C := by
  let g := compileGates ell (List.range ell) (padded s C.gates)
  let ws := slots ell (List.range ell) s
  let base := gateStart ell ell s
  have hlen := padded_length' s C.gates
  have hg := compileGates_closedForm ell (List.range ell) 0 (padded s C.gates)
  simp only [List.length_range, gateStart_zero, slots_zero, Nat.zero_add, hlen] at hg
  have hg1 := congrArg Prod.fst hg
  have hg2 : g.2 = ws := congrArg Prod.snd hg
  have hbase : ell+g.1.length = base := by
    have h := length_compileGates_exact ell (List.range ell) 0 (padded s C.gates)
    simp only [List.length_range, gateStart_zero, slots_zero, Nat.zero_add, hlen] at h
    change g.1.length = base-ell at h
    have hb : ell ≤ base := by simp [base,gateStart]
    omega
  have hm : ((boundedRange clock s).flatMap fun j =>
      nativeBlock (gateStart ell ell j) (nativeSlots clock ell j)
        (C.gates.getD j (0,0)) (decide (j < C.gates.length))).map interpret = g.1 := by
    rw [boundedRange_of_le _ _ hs, List.map_flatMap]
    have heq : g.1 = (List.range s).flatMap (fun j =>
      compileGate (gateStart ell ell j) (slots ell (List.range ell) j)
        ((padded s C.gates).getD j none)) := by
      rw [mapIdx_getD _ _ none, hlen] at hg1
      exact hg1
    rw [heq]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    have hi := List.mem_range.mp hj
    rw [nativeSlots_exact _ _ _ he (by omega), padded_getD _ _ _ hi]
    by_cases h : j < C.gates.length
    · simpa [h] using nativeBlock_exact (gateStart ell ell j) (slots ell (List.range ell) j)
        (some (C.gates.getD j (0,0)))
    · have hdef : C.gates.getD j (0,0) = (0,0) := by simp [Nat.le_of_not_lt h]
      simpa [h,hdef] using nativeBlock_exact (gateStart ell ell j) (slots ell (List.range ell) j) none
  have hout := compileOutputs_closedForm base ws C.outs 0
  simp only [Nat.zero_mul, Nat.add_zero,Nat.zero_add] at hout
  simp only [nativePlan, compile, List.map_append, hm, nativeSlots_exact _ _ _ he hs]
  change (g.1 ++ ((C.outs.mapIdx (fun j w => nativeSelect (base+j*(ws.length+1)) ws w)).flatten).map interpret,
      (List.range C.outs.length).map (fun j => base+j*(ws.length+1)+ws.length)) =
    (g.1 ++ (compileOutputs (ell+g.1.length) g.2 C.outs).1,
      (compileOutputs (ell+g.1.length) g.2 C.outs).2)
  rw [hbase,hg2,hout]
  congr 1
  rw [List.map_flatten, map_mapIdx_eq]
  simp only [nativeSelect_exact]

end PPSLattice.FixedTopology

end FILE_GarbNativeTopology

section FILE_GarbNativeRows

set_option autoImplicit false
set_option maxHeartbeats 900000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem sliceWidth_exact (clock data : Str) (off count : ℕ) (h : count ≤ clock.length) :
    sliceWidth clock data off count =
      List.ofFn (fun i : Fin count => data.getD (off+i.val) false) := by
  rw [sliceWidth, boundedRange_of_le _ _ h]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem sliceWidth_le (clock data : Str) (off count : ℕ) :
    (sliceWidth clock data off count).length ≤ count := by
  simp [sliceWidth, boundedRange]

theorem prfWord_args (F : PRFFamily) (nField k q : Str) :
    prfWord F (BeyondDS.tup [nField,k,q]) =
      List.ofFn (F (BeyondDS.decNat nField) (readLabel (BeyondDS.decNat nField) k) q) := by
  unfold prfWord
  rw [BeyondDS.untup_tup_checked]
  rfl

theorem rawXor_ofFn {n : ℕ} (a b : Label n) :
    TwoKeyTree.rawXor (List.ofFn a) (List.ofFn b) = List.ofFn (xorLabel a b) := by
  apply List.ext_getElem
  · simp [TwoKeyTree.rawXor]
  · intro i hi hj
    simp [TwoKeyTree.rawXor,xorLabel]

end PPSLattice.GarbRows

end FILE_GarbNativeRows

section FILE_GarbNativeRealRows

set_option autoImplicit false
set_option maxHeartbeats 900000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem nativeFullWire_exact (nField raw internal : Str) (ell j : ℕ) (b : Bool) :
    nativeFullWire nField raw internal ell j b =
      List.ofFn (wireLabel (fullKey (BeyondDS.decNat nField) ell raw internal j) b) := by
  by_cases h : j < ell <;> simp [nativeFullWire,fullKey,h,nativeWire_exact]

theorem nativeFlip_exact (nField raw internal : Str) (ell j : ℕ) :
    nativeFlip nField raw internal ell j = (fullKey (BeyondDS.decNat nField) ell raw internal j).flip := by
  rw [nativeFlip,nativeFullWire_exact]
  let n := BeyondDS.decNat nField
  let K := fullKey n ell raw internal j
  change (List.ofFn (wireLabel K false)).getD n false = K.flip
  have hread : readLabel (n+1) (List.ofFn (wireLabel K false)) = wireLabel K false := by
    simpa only [List.append_nil] using readLabel_ofFn_append (wireLabel K false) []
  have h := congrArg (@color n) hread
  change (List.ofFn (wireLabel K false)).getD n false = color (wireLabel K false) at h
  rw [h,wireLabel_color]
  simp

end PPSLattice.GarbRows

end FILE_GarbNativeRealRows

section FILE_GarbCoinWords

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  classical
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [PMF.mem_support_iff] at ha
    simp [ha]

theorem uniform_length (n : ℕ) (w : Str) (h : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

theorem map_congr_support {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  apply bind_congr_support
  intro a ha
  simp [h a ha]

end PPSLattice.GarbRows

end FILE_GarbCoinWords

section FILE_GarbRedactedRows

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- Under well-scoped evaluation, a gate's sole reachable row is the row formed
by the active left/right labels. Any different row uses a hidden port. -/
theorem inactive_row_hidden {n : ℕ} (L R : WireKeys n) (a b : Bool) (r : Row)
    (h : r ≠ row (wireLabel L a) (wireLabel R b)) :
    xor r.1 L.flip ≠ a ∨ xor r.2 R.flip ≠ b := by
  by_contra hn
  push Not at hn
  obtain ⟨hl,hr⟩ := hn
  have cancel (x y : Bool) : xor (xor x y) y = x := by cases x <;> cases y <;> decide
  apply h
  apply Prod.ext
  · simp only [row,wireLabel_color]
    rw [← hl,cancel]
  · simp only [row,wireLabel_color]
    rw [← hr,cancel]

end PPSLattice.GarbRows

end FILE_GarbRedactedRows

section FILE_GarbHybridCells

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem scoped_cell (gs : List FixedTopology.Gate) (base : ℕ) (i : Fin gs.length)
    (h : FixedTopology.WellScoped base gs) : gs[i].left < base+i.val ∧ gs[i].right < base+i.val := by
  induction gs generalizing base with
  | nil => exact Fin.elim0 i
  | cons g gs ih =>
    obtain ⟨hl,hr,hs⟩ := h
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using And.intro hl hr
    · have h' := ih (base+1) j hs
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'

private theorem rank_bound (r : Row) : rowNumber r < 4 := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem hiddenPortAt_spec {n : ℕ} (K : ℕ → WireKeys n) (start : Str)
    (gs : List FixedTopology.Gate) (i : Fin gs.length) (r : Row)
    (h : FixedTopology.WellScoped start.length gs) (hr : r ≠ activeRowAt K start gs i) :
    let wire := portKeyAt K gs i r (hiddenPortAt K start gs i r)
    wire.1 < start.length+i.val ∧ wire.2 ≠
      (FixedTopology.run start (gs.take i.val)).getD wire.1 false := by
  let prior := FixedTopology.run start (gs.take i.val)
  let g := gs[i]
  have hScope := scoped_cell gs start.length i h
  have ha := inactive_row_hidden (K g.left) (K g.right)
    (prior.getD g.left false) (prior.getD g.right false) r hr
  by_cases hh : xor r.1 (K g.left).flip = prior.getD g.left false
  · have h' := ha.resolve_left (not_not.mpr hh)
    have hp : hiddenPortAt K start gs i r = true := decide_eq_true hh
    dsimp only
    rw [hp]
    exact ⟨hScope.2,h'⟩
  · have hp : hiddenPortAt K start gs i r = false := decide_eq_false hh
    dsimp only
    rw [hp]
    exact ⟨hScope.1,hh⟩

/-- If the hidden key is internal, its producing gate precedes the target
cell. Every row of that producing gate lies earlier in the hybrid. -/
theorem hiddenPortAt_earlier {n : ℕ} (K : ℕ → WireKeys n) (start : Str)
    (gs : List FixedTopology.Gate) (i : Fin gs.length) (r : Row)
    (h : FixedTopology.WellScoped start.length gs) (hr : r ≠ activeRowAt K start gs i) :
    let w := (portKeyAt K gs i r (hiddenPortAt K start gs i r)).1
    start.length ≤ w → ∀ q : Row, cellNumber (w-start.length) q < cellNumber i.val r := by
  intro w hw q
  have hs := (hiddenPortAt_spec K start gs i r h hr).1
  have hq := rank_bound q
  unfold cellNumber
  change w < start.length+i.val at hs
  omega

/-- Replace just the off-path cells earlier than the cut. The random row word
is left opaque here so the same definition applies to every PRF hybrid. -/
def hybridTableAt {n : ℕ} (F : PRFFunction n) (nonce : Str) (K : ℕ → WireKeys n)
    (start : Str) (gs : List FixedTopology.Gate) (cut : ℕ) (i : Fin gs.length)
    (randomRows : Table (n+1)) : Table (n+1) :=
  let g := gs[i]
  let active := activeRowAt K start gs i
  fun r => if cellNumber i.val r < cut ∧ r ≠ active then randomRows r else
    realTable F nonce i.val (K g.left) (K g.right) (K (start.length+i.val)) g.table r

end PPSLattice.GarbRows

end FILE_GarbHybridCells

section FILE_GarbHiddenKey

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- Change one seed field without touching its permutation bit or any other
wire. The dummy value can be public when its actual uses go through an oracle. -/
def setSeed {n : ℕ} (K : ℕ → WireKeys n) (j : ℕ) (b : Bool) (seed : Label n) (i : ℕ) : WireKeys n :=
  ⟨fun z => if i=j ∧ z=b then seed else (K i).key z,(K i).flip⟩

theorem setSeed_active_label {n : ℕ} (K : ℕ → WireKeys n) (j : ℕ) (b : Bool) (seed : Label n)
    (i : ℕ) (a : Bool) (h : ¬ (i=j ∧ a=b)) :
    wireLabel (setSeed K j b seed i) a = wireLabel (K i) a := by
  unfold wireLabel setSeed
  dsimp only
  rw [if_neg h]

private theorem run_consistent_prefix (start : Str) (gs : List FixedTopology.Gate) (k w : ℕ)
    (hw : w < (FixedTopology.run start (gs.take k)).length) :
    (FixedTopology.run start (gs.take k)).getD w false = (FixedTopology.run start gs).getD w false := by
  have ha := FixedTopology.getD_run_of_lt (FixedTopology.run start (gs.take k)) (gs.drop k) w hw
  rw [← FixedTopology.run_append,List.take_append_drop] at ha
  exact ha.symm

private theorem producedGateValue (start : Str) (gs : List FixedTopology.Gate) (i : Fin gs.length) :
    let prior := FixedTopology.run start (gs.take i.val)
    let g := gs[i]
    g.table (prior.getD g.left false) (prior.getD g.right false) =
      (FixedTopology.run start gs).getD (start.length+i.val) false := by
  let prior := FixedTopology.run start (gs.take i.val)
  let g := gs[i]
  have hTake : gs.take (i.val+1) = gs.take i.val ++ [g] :=
    List.take_succ_eq_append_getElem i.isLt
  have hb : prior.length = start.length+i.val := by
    unfold prior
    rw [FixedTopology.run_length,List.length_take,Nat.min_eq_left i.isLt.le]
  have hl : FixedTopology.run start (gs.take (i.val+1)) = FixedTopology.step prior g := by
    rw [hTake,FixedTopology.run_append,FixedTopology.run_cons,FixedTopology.run_nil]
  have hIdx : start.length+i.val < (FixedTopology.run start (gs.take (i.val+1))).length := by
    rw [hl,FixedTopology.step_length,hb]
    omega
  rw [← run_consistent_prefix start gs (i.val+1) (start.length+i.val) hIdx,hl,← hb]
  unfold FixedTopology.step
  rw [List.getD_append_right _ _ _ _ (Nat.le_refl _),Nat.sub_self]
  rfl

/-- The real plaintext of the reachable row also excludes the hidden seed,
even at the gate where the target wire's two labels were originally sampled. -/
theorem produced_active_label_unchanged {n : ℕ} (K : ℕ → WireKeys n) (start : Str)
    (gs : List FixedTopology.Gate) (i : Fin gs.length) (j : ℕ)
    (hidden : Bool) (dummy : Label n) (hj : (FixedTopology.run start gs).getD j false ≠ hidden) :
    let prior := FixedTopology.run start (gs.take i.val)
    let g := gs[i]
    let b := g.table (prior.getD g.left false) (prior.getD g.right false)
    wireLabel (setSeed K j hidden dummy (start.length+i.val)) b =
      wireLabel (K (start.length+i.val)) b := by
  dsimp only
  apply setSeed_active_label
  rintro ⟨he,hb⟩
  apply hj
  rw [← he,← producedGateValue start gs i]
  exact hb

end PPSLattice.GarbRows

end FILE_GarbHiddenKey

section FILE_GarbOracleTable

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

private theorem addressedPad_real {n : ℕ} (F : PRFFunction n) (K : ℕ → WireKeys n)
    (j : ℕ) (hidden : Bool) (dummy : Label n) (w : ℕ) (side : Bool) (address : Str) :
    addressedPad F (setSeed K j hidden dummy) j hidden (F ((K j).key hidden)) w side address =
      F ((K w).key side) address := by
  by_cases h : w=j ∧ side=hidden
  · obtain ⟨rfl,rfl⟩ := h
    simp [addressedPad]
  · simp [addressedPad,setSeed,h]

private theorem realOracleRow_actual {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (dummy : Label n)
    (base i : ℕ) (g : FixedTopology.Gate) (r : Row)
    (hPlain : wireLabel (setSeed K j hidden dummy (base+i))
      (g.table (xor r.1 (K g.left).flip) (xor r.2 (K g.right).flip)) =
      wireLabel (K (base+i)) (g.table (xor r.1 (K g.left).flip) (xor r.2 (K g.right).flip))) :
    realOracleRow F nonce (setSeed K j hidden dummy) j hidden (F ((K j).key hidden))
      base i g r =
      realTable F nonce i (K g.left) (K g.right) (K (base+i)) g.table r := by
  have hColor (x y : Bool) : xor (xor x y) y=x := by cases x <;> cases y <;> decide
  unfold realOracleRow realTable
  dsimp only
  have he (w : ℕ) : (setSeed K j hidden dummy w).flip = (K w).flip := rfl
  simp only [he,addressedPad_real,hPlain,pad,wireLabel_seed,row,wireLabel_color,hColor]

private theorem activeRowAt_setSeed {n : ℕ} (K : ℕ → WireKeys n) (start : Str)
    (gs : List FixedTopology.Gate) (j : ℕ) (hidden : Bool) (dummy : Label n)
    (i : Fin gs.length) :
    activeRowAt (setSeed K j hidden dummy) start gs i = activeRowAt K start gs i := by
  unfold activeRowAt row
  simp only [wireLabel_color]
  rfl

/-- Replaying the challenge with a real PRF oracle reconstructs the full
prefix hybrid from a tape with only the designated seed field replaced by a
dummy. Before the producing gate, all relevant plaintexts already avoid that
field. At the producing gate, every inactive row is redacted. -/
theorem oracleHybridTable_actual {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (j : ℕ) (hidden : Bool) (dummy : Label n) (cut : ℕ)
    (i : Fin gs.length) (randomRows : Table (n+1))
    (hScope : FixedTopology.WellScoped start.length gs)
    (hj : (FixedTopology.run start gs).getD j false ≠ hidden)
    (hOrigin : ∀ r, j = start.length+i.val → cellNumber i.val r < cut) :
    oracleHybridTable F nonce (setSeed K j hidden dummy) start gs
      j hidden (F ((K j).key hidden)) cut i randomRows =
      hybridTableAt F nonce K start gs cut i randomRows := by
  funext r
  unfold oracleHybridTable hybridTableAt
  simp only [activeRowAt_setSeed]
  split
  · rfl
  · rename_i hRep
    apply realOracleRow_actual
    by_cases h : j=start.length+i.val
    · have hA : r=activeRowAt K start gs i := by
        by_contra ha
        exact hRep ⟨hOrigin r h,ha⟩
      subst r
      have hh (a b : Bool) : xor (xor a b) b=a := by cases a <;> cases b <;> decide
      simp only [activeRowAt,row,wireLabel_color,hh]
      exact produced_active_label_unchanged K start gs i j hidden dummy hj
    · apply setSeed_active_label
      intro hz
      exact h hz.1.symm

/-- The real auxiliary circuit never emits an input seed as plaintext.
It is therefore exact after replacing only the protected indexed input
side by its oracle calls. -/
theorem oracleAuxRow_actual {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (dummy : Label n)
    (base i : ℕ) (g : FixedTopology.Gate) (r : Row) (h : j < base) :
    realOracleRow F nonce (setSeed K j hidden dummy) j hidden (F ((K j).key hidden))
      base i g r =
      realTable F nonce i (K g.left) (K g.right) (K (base+i)) g.table r := by
  apply realOracleRow_actual
  apply setSeed_active_label
  intro he
  have eq := he.1
  omega

/-- At a next-to-be-redacted row, its selected hidden port exists and its
seed is inactive in the full clear computation. If it was produced internally,
the producing gate was already passed by the cut. -/
theorem oracleTargetInvariant {n : ℕ} (K : ℕ → WireKeys n) (start : Str)
    (gs : List FixedTopology.Gate) (i : Fin gs.length) (r : Row)
    (hs : FixedTopology.WellScoped start.length gs) (hr : r ≠ activeRowAt K start gs i) :
    let wire := portKeyAt K gs i r (hiddenPortAt K start gs i r)
    ((FixedTopology.run start gs).getD wire.1 false ≠ wire.2) ∧
      (∀ (j : Fin gs.length) (q : Row), wire.1 = start.length+j.val →
        cellNumber j.val q < cellNumber i.val r) := by
  let wire := portKeyAt K gs i r (hiddenPortAt K start gs i r)
  obtain ⟨hPrior, hHidden⟩ := hiddenPortAt_spec K start gs i r hs hr
  change wire.1 < start.length+i.val at hPrior
  change wire.2 ≠ (FixedTopology.run start (gs.take i.val)).getD wire.1 false at hHidden
  have hLen : (FixedTopology.run start (gs.take i.val)).length=start.length+i.val := by
    rw [FixedTopology.run_length,List.length_take,Nat.min_eq_left i.isLt.le]
  have hW : wire.1 < (FixedTopology.run start (gs.take i.val)).length := hLen ▸ hPrior
  have hStable := FixedTopology.getD_run_of_lt (FixedTopology.run start (gs.take i.val))
    (gs.drop i.val) wire.1 hW
  rw [← FixedTopology.run_append,List.take_append_drop] at hStable
  refine ⟨fun he => hHidden (he.symm.trans hStable),?_⟩
  intro j q hj
  change wire.1 = start.length+j.val at hj
  have hb : start.length ≤ wire.1 := by omega
  have ht := hiddenPortAt_earlier K start gs i r hs hr hb q
  change cellNumber (wire.1-start.length) q < cellNumber i.val r at ht
  have he : wire.1-start.length=j.val := by omega
  simpa only [he] using ht

/-- An auxiliary circuit has no access to the protected seed when that
slot is outside all its source-wire indices. -/
theorem realOracleRow_unused_slot {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (slot : ℕ) (side : Bool) (O : Str → Label (n+1))
    (base i : ℕ) (g : FixedTopology.Gate) (r : Row) (hl : g.left ≠ slot) (hr : g.right ≠ slot) :
    realOracleRow F nonce K slot side O base i g r =
      realTable F nonce i (K g.left) (K g.right) (K (base+i)) g.table r := by
  have hBool (a b : Bool) : xor (xor a b) b=a := by cases a <;> cases b <;> decide
  simp only [realOracleRow,realTable,addressedPad,hl,hr,false_and,if_false,
    pad,wireLabel_seed,row,wireLabel_color,hBool]

end PPSLattice.GarbRows

end FILE_GarbOracleTable

section FILE_GarbNativeOracle

set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

theorem replayLookup_exact (q : Str) (log : Memo) :
    replayLookup q log = (log.lookup q).getD [] := by
  induction log with
  | nil => rfl
  | cons a log ih =>
    obtain ⟨j,v⟩ := a
    by_cases h : j=q
    · subst j
      simp [replayLookup,List.lookup_cons]
    · have hb : (q == j) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simpa [replayLookup,List.lookup_cons,h,hb] using ih

theorem nativeOraclePad_exact (F : PRFFamily) (nField raw coins : Str) (ell : ℕ)
    (nonce : Str) (slot : ℕ) (hidden : Bool) (log : Memo) (i : ℕ)
    (r : Row) (port : Bool) (w : ℕ) (side : Bool) :
    let n := BeyondDS.decNat nField
    let K := fullKey n ell raw coins
    let oracle := fun address => readLabel (n+1) (replayLookup address log)
    nativeOraclePad (prfWord F) ((nField,raw,coins,ell,nonce),slot,hidden,log) (encNat i) r port w side =
      List.ofFn (addressedPad (F n) K slot hidden oracle w side (padAddress nonce i r port)) := by
  unfold nativeOraclePad addressedPad
  dsimp only
  split
  · rw [sliceWidth_exact _ _ _ _ (by
      simpa using Nat.succ_le_succ (BeyondDS.decNat_le_length nField))]
    simp only [Nat.zero_add]
    rfl
  · rw [prfWord_args,nativeFullWire_exact]
    let n := BeyondDS.decNat nField
    let K := fullKey n ell raw coins
    have hn := readLabel_ofFn_append (wireLabel (K w) side) []
    rw [List.append_nil] at hn
    have hk : readLabel n (List.ofFn (wireLabel (K w) side)) = (K w).key side := by
      funext k
      have hh := congrFun hn k.castSucc
      simpa [readLabel,wireLabel] using hh
    change List.ofFn (F n (readLabel n (List.ofFn (wireLabel (K w) side)))
      (nativeAddress nonce (encNat i) r port)) = _
    rw [hk]
    rfl

end PPSLattice.GarbRows

end FILE_GarbNativeOracle

section FILE_GarbNativeMoves

set_option autoImplicit false
set_option maxHeartbeats 1700000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[simp] theorem canonicalUnary_exact (w : Str) : canonicalUnary w = encNat (BeyondDS.decNat w) := by
  rw [canonicalUnary,boundedReplicate_of_le _ _ _ (BeyondDS.decNat_le_length w)]
  rfl

theorem canonicalCircuit_exact (w : Str) :
    canonicalCircuit w = (⟨(nativeCircuit w).1,(nativeCircuit w).2⟩ : RestrictedDec.Circuit).code := by
  have hg : canonicalGate = (fun w => BeyondDS.tup [
      encNat (BeyondDS.decNat ((BeyondDS.untup w).getD 0 [])),
      encNat (BeyondDS.decNat ((BeyondDS.untup w).getD 1 []))]) := by
    funext w
    simp [canonicalGate]
  have hu : canonicalUnary = (fun w => encNat (BeyondDS.decNat w)) :=
    funext canonicalUnary_exact
  simp [canonicalCircuit,hg,hu,nativeCircuit,RestrictedDec.Circuit.code,List.map_map,Function.comp_def]

theorem decCircuit_native (w : Str) :
    RestrictedDec.decCircuit w =
      if circuitAdmissible w then some ⟨(nativeCircuit w).1,(nativeCircuit w).2⟩ else none := by
  simp [RestrictedDec.decCircuit,circuitAdmissible,canonicalCircuit_exact,nativeCircuit]

def semanticNativeMove (tag code : Str) : GMove :=
  let C := if circuitAdmissible code then
    some (⟨(nativeCircuit code).1,(nativeCircuit code).2⟩ : RestrictedDec.Circuit) else none
  match moveTag tag with
  | 0 => .query C
  | 1 => .input code
  | 2 => .circ C
  | _ => .guess (code.headD false)

private theorem nativeParseAgreement (tag code : Str) :
    (match tag with
      | [false,false] => .query (RestrictedDec.decCircuit code)
      | [false,true] => .input code
      | [true,false] => .circ (RestrictedDec.decCircuit code)
      | _ => .guess (code.headD false)) = semanticNativeMove tag code := by
  cases tag with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => cases a <;> rfl
    | cons b tail =>
      cases tail with
      | nil => cases a <;> cases b <;> simp [semanticNativeMove,moveTag,decCircuit_native]
      | cons c rest => cases a <;> cases b <;> simp [semanticNativeMove,moveTag]

/-- The native tagged parser matches all original legal and malformed moves. -/
theorem decGMove_native (o : Str) :
    decGMove o = semanticNativeMove ((BeyondDS.untup o).getD 0 []) ((BeyondDS.untup o).getD 1 []) :=
  nativeParseAgreement _ _

end PPSLattice.GarbRows

end FILE_GarbNativeMoves

section FILE_GarbNativeClear

set_option autoImplicit false
set_option maxHeartbeats 1300000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem clearTape_exact (gs : List FixedTopology.GateCode) (x : Str) :
    gs.foldl (fun tape g => clearStep (tape,g)) x =
      FixedTopology.run x (gs.map FixedTopology.interpret) := by
  simp [clearStep,FixedTopology.run,List.foldl_map,Function.comp_def]

end PPSLattice.GarbRows

end FILE_GarbNativeClear

section FILE_GarbNativeOracleRows

set_option autoImplicit false
set_option maxHeartbeats 1800000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem nativeOracleRow_exact (F : PRFFamily) (nField raw coins : Str) (base : ℕ)
    (nonce : Str) (slot : ℕ) (hidden : Bool) (log : UniformPRF.Memo) (i : ℕ)
    (g : FixedTopology.GateCode) (r : Row) :
    let n := BeyondDS.decNat nField
    let K := fullKey n base raw coins
    let oracle := fun address => readLabel (n+1) (replayLookup address log)
    nativeOracleRow (prfWord F) ((nField,raw,coins,base,nonce),slot,hidden,log)
        (encNat i) (base+i) g r =
      List.ofFn (realOracleRow (F n) nonce K slot hidden oracle base i (FixedTopology.interpret g) r) := by
  unfold nativeOracleRow nativeGateSide realOracleRow
  simp only [nativeOraclePad_exact,nativeFlip_exact,nativeFullWire_exact,rawXor_ofFn]
  rfl

end PPSLattice.GarbRows

end FILE_GarbNativeOracleRows

section FILE_GarbNativeTarget

set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

private theorem read_port_prefix (x : Str) (gs : List FixedTopology.Gate) (i : Fin gs.length)
    (w : ℕ) (hw : w < x.length+i.val) :
    (FixedTopology.run x (gs.take i.val)).getD w false = (FixedTopology.run x gs).getD w false := by
  have hLen : (FixedTopology.run x (gs.take i.val)).length=x.length+i.val := by
    rw [FixedTopology.run_length,List.length_take,Nat.min_eq_left i.isLt.le]
  have hh := FixedTopology.getD_run_of_lt (FixedTopology.run x (gs.take i.val)) (gs.drop i.val) w (hLen ▸ hw)
  rw [← FixedTopology.run_append,List.take_append_drop] at hh
  exact hh.symm

private theorem target_bits (r : Row) (fL fR xL xR : Bool) (wL wR : ℕ) :
    (if xor r.1 fL=xL then (decide (xor r.2 fR ≠ xR),true,wR,xor r.2 fR)
      else (true,false,wL,xor r.1 fL)) =
    (decide (r ≠ (xor xL fL,xor xR fR)),decide (xor r.1 fL=xL),
      (if decide (xor r.1 fL=xL) then (wR,xor r.2 fR) else (wL,xor r.1 fL)).1,
      (if decide (xor r.1 fL=xL) then (wR,xor r.2 fR) else (wL,xor r.1 fL)).2) := by
  obtain ⟨a,b⟩ := r
  cases a <;> cases b <;> cases fL <;> cases fR <;> cases xL <;> cases xR <;> simp

/-- The decision is based only on clear values and permutation bits, so it
can be made before reading the marked oracle pad. -/
theorem nativeTarget_exact (nField raw coins nonce : Str) (ell : ℕ)
    (x : Str) (gs : List FixedTopology.GateCode) (i : Fin gs.length) (r : Row)
    (h : FixedTopology.WellScoped x.length (gs.map FixedTopology.interpret)) :
    let n := BeyondDS.decNat nField
    let K := fullKey n ell raw coins
    let G := gs.map FixedTopology.interpret
    let j : Fin G.length := ⟨i.val,by simpa [G] using i.isLt⟩
    let port := hiddenPortAt K x G j r
    let key := portKeyAt K G j r port
    nativeTarget (nField,raw,coins,ell,nonce) (FixedTopology.run x G) gs[i] r =
      (decide (r ≠ activeRowAt K x G j),port,key.1,key.2) := by
  let n := BeyondDS.decNat nField
  let K := fullKey n ell raw coins
  let G := gs.map FixedTopology.interpret
  let j : Fin G.length := ⟨i.val,by simpa [G] using i.isLt⟩
  let port := hiddenPortAt K x G j r
  let key := portKeyAt K G j r port
  change nativeTarget (nField,raw,coins,ell,nonce) (FixedTopology.run x G) gs[i] r =
    (decide (r ≠ activeRowAt K x G j),port,key.1,key.2)
  have hg : G[j] = FixedTopology.interpret gs[i] := by
    change (gs.map FixedTopology.interpret)[i.val]'(by simpa using i.isLt) =
      FixedTopology.interpret gs[i]
    rw [List.getElem_map]
    rfl
  have hScope := scoped_cell G x.length j h
  have hl := read_port_prefix x G j G[j].left hScope.1
  have hr := read_port_prefix x G j G[j].right hScope.2
  rw [hg] at hl hr
  change (FixedTopology.run x (G.take j.val)).getD gs[i].1 false =
    (FixedTopology.run x G).getD gs[i].1 false at hl
  change (FixedTopology.run x (G.take j.val)).getD gs[i].2.1 false =
    (FixedTopology.run x G).getD gs[i].2.1 false at hr
  unfold key nativeTarget nativeGateSide portKeyAt
  simp only [port,hiddenPortAt,activeRowAt,nativeFlip_exact,hg,wireLabel_color,FixedTopology.interpret,hl,hr,row]
  exact target_bits r (K gs[i].1).flip (K gs[i].2.1).flip
    ((FixedTopology.run x G).getD gs[i].1 false) ((FixedTopology.run x G).getD gs[i].2.1 false)
    gs[i].1 gs[i].2.1

end PPSLattice.GarbRows

end FILE_GarbNativeTarget

section FILE_GarbNativeHybridRow

set_option autoImplicit false
set_option maxHeartbeats 2200000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

private theorem readTables_at {n count : ℕ} (raw : Str) (i : Fin count) :
    (readTables n count raw).getD i.val (fun _ _ => false) =
      (tableBits n).symm (readLabel (4*n) (raw.drop (4*n*i.val))) := by
  induction count generalizing raw with
  | zero => exact Fin.elim0 i
  | succ count ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have h := ih (raw.drop (4*n)) j
      simpa only [Fin.val_succ,readTables,List.getD_cons_succ,List.drop_drop,Nat.mul_succ,Nat.add_comm] using h

private theorem rowFromTape {n count : ℕ} (raw clock : Str) (i : Fin count) (r : Row)
    (h : n ≤ clock.length) :
    sliceWidth clock raw (n*cellNumber i.val r) n =
      List.ofFn ((readTables n count raw).getD i.val (fun _ _ => false) r) := by
  rw [sliceWidth_exact _ _ _ _ h,readTables_at]
  congr 1
  funext j
  simp only [tableBits_symm_index,readLabel,List.getD_eq_getElem?_getD,List.getElem?_drop,
    cellNumber,tableIndex_val]
  have hJ : n*(4*i.val+rowNumber r)+j.val = 4*n*i.val+(j.val+n*rowNumber r) := by ring
  rw [hJ]

/-- Every emitted native row is the exact semantic partially redacted row
for these compiled gates, including independent tape padding on short words. -/
theorem nativeHybridRow_exact (F : PRFFamily) (nField raw coins nonce : Str) (ell : ℕ)
    (slot : ℕ) (side : Bool) (log : UniformPRF.Memo)
    (x : Str) (gates : List FixedTopology.GateCode) (i : Fin gates.length) (r : Row)
    (cut : ℕ) (rowTape clock : Str) (hIx : i.val ≤ clock.length)
    (hScoped : FixedTopology.WellScoped x.length (gates.map FixedTopology.interpret))
    (hInput : x.length=ell) :
    let n := BeyondDS.decNat nField
    let K := fullKey n ell raw coins
    let gs := gates.map FixedTopology.interpret
    let j : Fin gs.length := ⟨i.val,by simpa [gs] using i.isLt⟩
    let O := fun addr => readLabel (n+1) (replayLookup addr log)
    let rnd := (readTables (n+1) gates.length rowTape).getD i.val (fun _ _ => false)
    nativeHybridRow (prfWord F) (((nField,raw,coins,ell,nonce),slot,side,log),
      FixedTopology.run x gs,rowTape,cut,clock) i.val gates[i] r =
      List.ofFn (oracleHybridTable (F n) nonce K x gs slot side O cut j rnd r) := by
  dsimp only
  let n := BeyondDS.decNat nField
  let K := fullKey n ell raw coins
  let gs := gates.map FixedTopology.interpret
  let j : Fin gs.length := ⟨i.val,by simpa [gs] using i.isLt⟩
  have ht := congrArg (fun z : Bool × Bool × ℕ × Bool => z.1)
    (nativeTarget_exact nField raw coins nonce ell x gates i r hScoped)
  change (nativeTarget (nField,raw,coins,ell,nonce) (FixedTopology.run x gs) gates[i] r).1 =
    decide (r ≠ activeRowAt K x gs j) at ht
  have hg : gs[j] = FixedTopology.interpret gates[i] := by
    change (gates.map FixedTopology.interpret)[i.val]'(by simpa using i.isLt) = _
    rw [List.getElem_map]
    rfl
  unfold nativeHybridRow oracleHybridTable
  dsimp only
  rw [ht,← Bool.decide_and]
  let cond := cellNumber i.val r < cut ∧ r ≠ activeRowAt K x gs j
  change (if decide cond then _ else _) = List.ofFn (if cond then _ else _)
  by_cases hc : cond
  · rw [if_pos (decide_eq_true hc),if_pos hc]
    have hWidth : n+1 ≤ (false::nField).length :=
      Nat.succ_le_succ (BeyondDS.decNat_le_length nField)
    exact rowFromTape rowTape (false::nField) i r hWidth
  · have hFalse : ¬ decide cond = true := by simp only [decide_eq_true_eq,hc,not_false_eq_true]
    rw [if_neg hFalse,if_neg hc,boundedReplicate_of_le _ _ _ hIx]
    change nativeOracleRow (prfWord F) ((nField,raw,coins,ell,nonce),slot,side,log)
      (encNat i.val) (ell+i.val) gates[i] r = _
    rw [nativeOracleRow_exact,hInput,hg]

end PPSLattice.GarbRows

end FILE_GarbNativeHybridRow

section FILE_GarbHybridIndex

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem hybridTraceFromRows_length {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (cut number : ℕ) (clear : Str) (gs : List FixedTopology.Gate)
    (rows : List (Table (n+1))) :
    (hybridTraceFromRows F nonce K cut number clear gs rows).length=gs.length := by
  induction gs generalizing number clear rows with
  | nil => rfl
  | cons g gs ih => simp only [hybridTraceFromRows,List.length_cons,ih]

private theorem hybridTraceFromRows_index {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (cut number : ℕ) (clear : Str) (gs : List FixedTopology.Gate)
    (rows : List (Table (n+1))) (i : Fin gs.length) (r : Row) :
    let prior := FixedTopology.run clear (gs.take i.val)
    let g := gs[i]
    let a := wireLabel (K g.left) (prior.getD g.left false)
    let b := wireLabel (K g.right) (prior.getD g.right false)
    ((hybridTraceFromRows F nonce K cut number clear gs rows)[i.val]'(by
      simpa only [hybridTraceFromRows_length] using i.isLt)) r =
      if cellNumber (number+i.val) r < cut ∧ r ≠ row a b then
        rows.getD i.val (fun _ _ => false) r
      else realTable F nonce (number+i.val) (K g.left) (K g.right) (K (clear.length+i.val)) g.table r := by
  induction gs generalizing number clear rows with
  | nil => exact Fin.elim0 i
  | cons g gs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases rows <;> rfl
    · have h := ih (number+1) (FixedTopology.step clear g) rows.tail j
      have hg : (g::gs)[j.succ]=gs[j] := rfl
      change ((hybridTraceFromRows F nonce K cut (number+1) (FixedTopology.step clear g) gs rows.tail)[j.val]'(by
        simpa only [hybridTraceFromRows_length] using j.isLt)) r = _
      rw [hg]
      simpa only [Fin.val_succ,List.take_succ_cons,FixedTopology.run_cons,FixedTopology.step_length,
        List.getD_eq_getElem?_getD,List.getElem?_tail,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

/-- The deterministic tape replay uses the same indexed table as the local
protected-port proof. -/
theorem hybridTraceFromRows_index_zero {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (cut : ℕ) (clear : Str) (gs : List FixedTopology.Gate)
    (rows : List (Table (n+1))) (i : Fin gs.length) :
    (hybridTraceFromRows F nonce K cut 0 clear gs rows)[i.val]'(by
      simpa only [hybridTraceFromRows_length] using i.isLt) =
      hybridTableAt F nonce K clear gs cut i (rows.getD i.val (fun _ _ => false)) := by
  funext r
  unfold hybridTableAt
  have h := hybridTraceFromRows_index F nonce K cut 0 clear gs rows i r
  dsimp only at h
  change _ = (if cellNumber i.val r < cut ∧ r ≠ activeRowAt K clear gs i then
    rows.getD i.val (fun _ _ => false) r else
      realTable F nonce i.val (K gs[i].left) (K gs[i].right) (K (clear.length+i.val)) gs[i].table r)
  change _ = (if cellNumber (0+i.val) r < cut ∧ r ≠ activeRowAt K clear gs i then
    rows.getD i.val (fun _ _ => false) r else
      realTable F nonce (0+i.val) (K gs[i].left) (K gs[i].right) (K (clear.length+i.val)) gs[i].table r) at h
  simpa only [Nat.zero_add] using h

end PPSLattice.GarbRows

end FILE_GarbHybridIndex

section FILE_GarbCircuitReplay

set_option autoImplicit false
set_option maxHeartbeats 1700000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def renderOracleCircuit {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (slot : ℕ) (side : Bool) (O : Str → Label (n+1)) (cut : ℕ)
    (randomRows : List (Table (n+1))) : Str :=
  let cells := List.ofFn fun i : Fin gs.length =>
    oracleHybridTable F nonce K start gs slot side O cut i (randomRows.getD i.val (fun _ _ => false))
  nonce ++ cells.flatMap tableWord ++ realOutputMasks K outs

theorem renderOracleCircuit_actual {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (slot : ℕ) (side : Bool) (dummy : Label n) (cut : ℕ)
    (randomRows : List (Table (n+1))) (hScope : FixedTopology.WellScoped start.length gs)
    (hHidden : (FixedTopology.run start gs).getD slot false ≠ side)
    (hOrigin : ∀ (i : Fin gs.length) (r : Row), slot = start.length+i.val → cellNumber i.val r < cut) :
    renderOracleCircuit F nonce (setSeed K slot side dummy) start gs outs slot side
      (F ((K slot).key side)) cut randomRows =
      nonce ++ (hybridTraceFromRows F nonce K cut 0 start gs randomRows).flatMap tableWord ++
        realOutputMasks K outs := by
  let tables := hybridTraceFromRows F nonce K cut 0 start gs randomRows
  have hLen : tables.length=gs.length := hybridTraceFromRows_length _ _ _ _ _ _ _ _
  have hTables : (List.ofFn fun i : Fin gs.length =>
      oracleHybridTable F nonce (setSeed K slot side dummy) start gs slot side
        (F ((K slot).key side)) cut i (randomRows.getD i.val (fun _ _ => false)))=tables := by
    apply List.ext_getElem
    · simpa using hLen.symm
    · intro j h₁ h₂
      let i : Fin gs.length := ⟨j,by simpa [hLen] using h₂⟩
      rw [List.getElem_ofFn]
      change oracleHybridTable F nonce (setSeed K slot side dummy) start gs slot side
        (F ((K slot).key side)) cut i (randomRows.getD i.val (fun _ _ => false)) = tables[j]
      rw [oracleHybridTable_actual F nonce K start gs slot side dummy cut i _ hScope hHidden (hOrigin i)]
      exact (hybridTraceFromRows_index_zero F nonce K cut start gs randomRows i).symm
  unfold renderOracleCircuit
  rw [hTables]
  rfl

private theorem hybridTraceFromRows_zero {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (number : ℕ) (start : Str) (gs : List FixedTopology.Gate)
    (rs : List (Table (n+1))) :
    hybridTraceFromRows F nonce K 0 number start gs rs =
      realTables F nonce number start.length K gs := by
  induction gs generalizing number start rs with
  | nil => rfl
  | cons g gs ih =>
    simp [hybridTraceFromRows,realTables,ih,FixedTopology.step_length]

/-- Matching the individual oracle rows gives the full real circuit word
at cut zero. The output permutation bits have no protected-seed dependency. -/
theorem renderOracleAux_of_rows {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K stored : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (slot : ℕ) (side : Bool) (O : Str → Label (n+1))
    (hTag : ∀ w, (stored w).flip=(K w).flip)
    (hRow : ∀ (i : Fin gs.length) (r : Row),
      realOracleRow F nonce stored slot side O start.length i.val gs[i] r =
        realTable F nonce i.val (K gs[i].left) (K gs[i].right) (K (start.length+i.val)) gs[i].table r) :
    renderOracleCircuit F nonce stored start gs outs slot side O 0 [] =
      nonce ++ (realTables F nonce 0 start.length K gs).flatMap tableWord ++ realOutputMasks K outs := by
  let tables := hybridTraceFromRows F nonce K 0 0 start gs []
  have hLen : tables.length=gs.length := hybridTraceFromRows_length _ _ _ _ _ _ _ _
  have hTables : (List.ofFn fun i : Fin gs.length =>
      oracleHybridTable F nonce stored start gs slot side O 0 i (fun _ _ => false))=tables := by
    apply List.ext_getElem
    · simpa using hLen.symm
    · intro j h₁ h₂
      let i : Fin gs.length := ⟨j,by simpa [hLen] using h₂⟩
      rw [List.getElem_ofFn]
      change oracleHybridTable F nonce stored start gs slot side O 0 i (fun _ _ => false) = tables[j]
      change oracleHybridTable F nonce stored start gs slot side O 0 i (fun _ _ => false) =
        (hybridTraceFromRows F nonce K 0 0 start gs [])[i.val]'(by
          simpa only [hybridTraceFromRows_length] using i.isLt)
      rw [hybridTraceFromRows_index_zero F nonce K 0 start gs [] i]
      funext r
      simp only [oracleHybridTable,hybridTableAt,Nat.not_lt_zero,false_and,if_false]
      exact hRow i r
  unfold renderOracleCircuit
  simp only [List.getD_nil,hTables]
  change nonce ++ tables.flatMap tableWord ++ realOutputMasks stored outs = _
  unfold tables
  rw [hybridTraceFromRows_zero]
  simp only [realOutputMasks,hTag]

theorem renderOracleAux_setup {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (slot : ℕ) (side : Bool) (dummy : Label n) (h : slot<start.length) :
    renderOracleCircuit F nonce (setSeed K slot side dummy) start gs outs slot side
      (F ((K slot).key side)) 0 [] =
      nonce ++ (realTables F nonce 0 start.length K gs).flatMap tableWord ++ realOutputMasks K outs := by
  apply renderOracleAux_of_rows F nonce K (setSeed K slot side dummy) start gs outs slot side
    (F ((K slot).key side)) (fun _ => rfl)
  intro i r
  exact oracleAuxRow_actual F nonce K slot side dummy start.length i.val gs[i] r h

theorem renderOracleAux_unused {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (slot : ℕ) (side : Bool) (O : Str → Label (n+1)) (h : start.length+gs.length ≤ slot)
    (hScope : FixedTopology.WellScoped start.length gs) :
    renderOracleCircuit F nonce K start gs outs slot side O 0 [] =
      nonce ++ (realTables F nonce 0 start.length K gs).flatMap tableWord ++ realOutputMasks K outs := by
  apply renderOracleAux_of_rows _ _ _ _ _ _ _ _ _ _ (fun _ => rfl)
  intro i r
  have hPorts := scoped_cell gs start.length i hScope
  have hi := i.isLt
  exact realOracleRow_unused_slot F nonce K slot side O start.length i.val gs[i] r (by omega) (by omega)

end PPSLattice.GarbRows

end FILE_GarbCircuitReplay

section FILE_GarbNativeHybridBits

set_option autoImplicit false
set_option maxHeartbeats 3200000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem nativeHybridBits_exact (F : PRFFamily) (nField raw coins nonce : Str) (ell : ℕ)
    (slot : ℕ) (side : Bool) (log : UniformPRF.Memo)
    (x : Str) (gates : List FixedTopology.GateCode) (outs : List ℕ) (cut : ℕ)
    (rowTape clock : Str) (hClock : gates.length ≤ clock.length)
    (hScope : FixedTopology.WellScoped x.length (gates.map FixedTopology.interpret)) (hx : x.length=ell) :
    let n := BeyondDS.decNat nField
    let K := fullKey n ell raw coins
    let gs := gates.map FixedTopology.interpret
    let O := fun addr => readLabel (n+1) (replayLookup addr log)
    nativeHybridBits (prfWord F) (((nField,raw,coins,ell,nonce),slot,side,log),
      FixedTopology.run x gs,rowTape,cut,clock) gates outs =
      renderOracleCircuit (F n) nonce K x gs outs slot side O cut (readTables (n+1) gates.length rowTape) := by
  let n := BeyondDS.decNat nField
  let K := fullKey n ell raw coins
  let gs := gates.map FixedTopology.interpret
  let O := fun addr => readLabel (n+1) (replayLookup addr log)
  let rnd := readTables (n+1) gates.length rowTape
  let job : RenderContext := (((nField,raw,coins,ell,nonce),slot,side,log),
      FixedTopology.run x gs,rowTape,cut,clock)
  let tables := List.ofFn fun i : Fin gs.length =>
    oracleHybridTable (F n) nonce K x gs slot side O cut i (rnd.getD i.val (fun _ _ => false))
  have hWords : gates.mapIdx (nativeHybridTableWord (prfWord F) job) =
      tables.map tableWord := by
    apply List.ext_getElem
    · simp [tables,gs]
    · intro k h₁ h₂
      have hk : k < gates.length := by simpa only [List.length_mapIdx] using h₁
      let i : Fin gates.length := ⟨k,hk⟩
      simp only [List.getElem_mapIdx,tables,List.getElem_map,List.getElem_ofFn]
      rw [tableWord_rows]
      unfold nativeHybridTableWord
      congr 1
      funext r
      exact nativeHybridRow_exact F nField raw coins nonce ell slot side log x gates i r cut rowTape clock
        (hk.le.trans hClock) hScope hx
  change nativeHybridBits (prfWord F) job gates outs = _
  unfold nativeHybridBits nativeHybridPayload renderOracleCircuit
  change nonce ++ (gates.mapIdx (nativeHybridTableWord (prfWord F) job)).flatten ++
    outs.map (nativeFlip nField raw coins ell) =
    nonce ++ tables.flatMap tableWord ++ realOutputMasks K outs
  have hFlip : nativeFlip nField raw coins ell = (fun j => (K j).flip) := by
    funext j
    exact nativeFlip_exact nField raw coins ell j
  simp only [hWords,hFlip,List.flatMap_def,realOutputMasks]

end PPSLattice.GarbRows

end FILE_GarbNativeHybridBits

section FILE_GarbOracleDomain

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

abbrev PadIndex (nonceCount gateCount : ℕ) := Fin nonceCount × (Fin gateCount × Row × Bool)

/-- For a fixed pool of nonces and size cap, enumerate the only addresses
the adaptive circuit transcript can touch. The pool is fixed before replay. -/
def indexedAddress {n k g : ℕ} (nonces : Fin k → Label n) (i : PadIndex k g) : Str :=
  padAddress (List.ofFn (nonces i.1)) i.2.1.val i.2.2.1 i.2.2.2

end PPSLattice.GarbRows

namespace PPSLattice.UniformPRF

open GarbRows

/-- Query a public finite list and record the replies before local replay.
The oracle can use the earlier terms of the table in a lazy ideal simulation. -/
noncomputable def collect (answer : Memo → Str → PMF Str) :
    List Str → Memo → PMF Memo
  | [], seen => PMF.pure seen
  | q::qs, seen => (answer seen q).bind fun w => collect answer qs ((q,w)::seen)

theorem collect_real {n : ℕ} (F : PRFFunction n) (key : Label n) (qs : List Str)
    (seen : Memo) :
    collect (fun _ q => PMF.pure (List.ofFn (F key q))) qs seen =
      PMF.pure ((qs.map (fun q => (q,List.ofFn (F key q)))).reverse ++ seen) := by
  induction qs generalizing seen with
  | nil => rfl
  | cons q qs ih =>
    simp only [collect,PMF.pure_bind,ih,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]

end PPSLattice.UniformPRF

end FILE_GarbOracleDomain

section FILE_GarbBatchReplayLaw

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity
open PPSLattice.GarbRows

namespace PPSLattice.UniformPRF

@[simp] theorem decode_emitQuery (q : Str) : decodeMove (emitQuery q) = .query q := by
  simp [decodeMove,emitQuery]

@[simp] theorem decode_emitFinish (b : Bool) : decodeMove (emitFinish b) = .finish b := by
  simp [decodeMove,emitFinish]

/-- Separate the oracle's own memo from the observer's accumulated transcript.
Real and lazy-random oracles can then use the same collection procedure. -/
noncomputable def collectWithMemo (step : Memo → Str → PMF (Memo × Str)) :
    List Str → Memo → Memo → PMF Memo
  | [],_,log => PMF.pure log
  | q::qs,seen,log => (step seen q).bind fun out =>
    collectWithMemo step qs out.1 ((q,out.2)::log)

theorem collectWithMemo_real {n : ℕ} (F : PRFFunction n) (key : Label n)
    (qs : List Str) (seen log : Memo) :
    collectWithMemo (fun memory q => PMF.pure (memory,List.ofFn (F key q))) qs seen log =
      collect (fun _ q => PMF.pure (List.ofFn (F key q))) qs log := by
  induction qs generalizing log with
  | nil => rfl
  | cons q qs ih => simpa only [collectWithMemo,collect,PMF.pure_bind] using ih ((q,List.ofFn (F key q))::log)

structure BatchFrame where
  context : Str
  requests : List Str

abbrev FrameInvariant := Str → Str → List Str → Memo → Prop

/-- After the initial sample, the replay is a deterministic sequence of
queries. Only reachable serialized states and legal oracle replies are
required, so this contract permits finite activation truncation. -/
structure BatchTransitions (A : RestrictedDec.Adversary) (n : ℕ)
    (prepare : PMF BatchFrame) (pack : Str → Str → List Str → Memo → Str)
    (finish : Str → Memo → Bool) (good : FrameInvariant) : Prop where
  initial : A.activate n [] [] = prepare.map (fun frame =>
    match frame.requests with
    | [] => ([],emitFinish (finish frame.context []))
    | q::qs => (pack frame.context q qs [],emitQuery q))
  initial_good : ∀ frame ∈ prepare.support, ∀ q qs,
    frame.requests=q::qs → good frame.context q qs []
  resume : ∀ context q qs log reply, good context q qs log → reply.length=n+1 →
    A.activate n (pack context q qs log) reply = PMF.pure
      (let log' := (q,reply)::log
       match qs with
       | [] => ([],emitFinish (finish context log'))
       | q'::more => (pack context q' more log',emitQuery q'))
  preserve : ∀ context q q' qs log reply, good context q (q'::qs) log → reply.length=n+1 →
    good context q' qs ((q,reply)::log)

def SizedMemo (n : ℕ) (seen : Memo) : Prop := ∀ e ∈ seen, e.2.length=n+1

def SizedResponse (n : ℕ) (step : Memo → Str → PMF (Memo × Str)) : Prop :=
  ∀ seen q out, SizedMemo n seen → out ∈ (step seen q).support →
    out.2.length=n+1 ∧ SizedMemo n out.1

theorem sizedResponse_real {n : ℕ} (F : GarbRows.PRFFunction n) (key : GarbRows.Label n) :
    SizedResponse n (fun seen q => PMF.pure (seen,List.ofFn (F key q))) := by
  intro seen q out hSeen hOut
  have hEq : out = (seen,List.ofFn (F key q)) := by simpa using hOut
  rw [hEq]
  exact ⟨by simp,hSeen⟩

private theorem oracleRun_batch_tail (A : RestrictedDec.Adversary) (n : ℕ)
    (step : Memo → Str → PMF (Memo × Str))
    (stepLen : SizedResponse n step)
    (prepare : PMF BatchFrame) (pack : Str → Str → List Str → Memo → Str)
    (finish : Str → Memo → Bool) (good : FrameInvariant) (h : BatchTransitions A n prepare pack finish good)
    (context q : Str) (qs : List Str) (log seen : Memo) (reply : Str) (fuel : ℕ)
    (hfuel : qs.length+1 ≤ fuel) (hgood : good context q qs log) (hlen : reply.length=n+1) (hseen : SizedMemo n seen) :
    oracleRun A n step fuel seen (pack context q qs log) reply =
      (collectWithMemo step qs seen ((q,reply)::log)).map (finish context) := by
  induction qs generalizing q log seen reply fuel with
  | nil =>
    obtain ⟨k,rfl⟩ : ∃ k, fuel=k+1 := ⟨fuel-1,by simp at hfuel; omega⟩
    simp only [oracleRun,h.resume _ _ _ _ _ hgood hlen,PMF.pure_bind,decode_emitFinish,collectWithMemo,PMF.pure_map]
  | cons query qs ih =>
    obtain ⟨k,rfl⟩ : ∃ k, fuel=k+1 := ⟨fuel-1,by simp at hfuel; omega⟩
    simp only [oracleRun,h.resume _ _ _ _ _ hgood hlen,PMF.pure_bind,decode_emitQuery,collectWithMemo,PMF.map_bind]
    apply bind_congr_support
    intro out hs
    exact ih query ((q,reply)::log) out.1 out.2 k (by simpa using hfuel)
      (h.preserve _ _ _ _ _ _ hgood hlen) (stepLen seen query out hseen hs).1
      (stepLen seen query out hseen hs).2

theorem oracleRun_batch (A : RestrictedDec.Adversary) (n : ℕ)
    (step : Memo → Str → PMF (Memo × Str))
    (stepLen : SizedResponse n step)
    (prepare : PMF BatchFrame) (pack : Str → Str → List Str → Memo → Str)
    (finish : Str → Memo → Bool) (good : FrameInvariant) (h : BatchTransitions A n prepare pack finish good)
    (fuel : ℕ) (hfuel : ∀ frame ∈ prepare.support, frame.requests.length ≤ fuel) :
    oracleRun A n step (fuel+1) [] [] [] =
      prepare.bind fun frame =>
        (collectWithMemo step frame.requests [] []).map (finish frame.context) := by
  rw [oracleRun,h.initial,PMF.bind_map]
  apply bind_congr_support
  intro frame hFrame
  cases hw : frame.requests with
  | nil => simp [hw,Function.comp_def,collectWithMemo,PMF.pure_map]
  | cons q qs =>
    simp only [hw,Function.comp_def,decode_emitQuery,collectWithMemo,PMF.map_bind]
    apply bind_congr_support
    intro out hs
    have hEmpty : SizedMemo n [] := by simp [SizedMemo]
    obtain ⟨hlen,hseen⟩ := stepLen [] q out hEmpty hs
    exact oracleRun_batch_tail A n step stepLen prepare pack finish good h frame.context q qs [] out.1 out.2 fuel
      (by simpa [hw] using hfuel frame hFrame) (h.initial_good frame hFrame q qs hw) hlen hseen

end PPSLattice.UniformPRF

end FILE_GarbBatchReplayLaw

section FILE_GarbNativeBatch

set_option autoImplicit false
set_option maxHeartbeats 2700000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.UniformPRF

@[simp] theorem decodeMemo_word (log : Memo) : decodeMemo (memoWord log) = log := by
  unfold decodeMemo memoWord
  rw [BeyondDS.untup_tup_checked]
  simp [List.map_map,Function.comp_def]

theorem batchStep_initial (prepare : Str × Str → Str × List Str)
    (finish : Str × Memo → Bool) (nField coins : Str) :
    batchStep prepare finish (BeyondDS.tup [nField,[],[],coins]) =
      let frame := prepare (nField,coins)
      batchContinue finish frame.1 frame.2 [] := by simp [batchStep]

theorem batchStep_resume (prepare : Str × Str → Str × List Str)
    (finish : Str × Memo → Bool) (nField coins ctx q : Str) (qs : List Str) (log : Memo) (reply : Str) :
    batchStep prepare finish (BeyondDS.tup [nField,batchPack ctx q qs log,reply,coins]) =
      batchContinue finish ctx qs ((q,reply)::log) := by
  have h : (batchPack ctx q qs log).isEmpty = false := by
    unfold batchPack
    cases ctx <;> rfl
  unfold batchStep
  simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,h,Bool.false_eq_true,if_false]
  simp [batchPack]

end PPSLattice.UniformPRF

end FILE_GarbNativeBatch

section FILE_GarbLocalReplies

set_option autoImplicit false
set_option maxHeartbeats 6500000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

theorem requestInputWord_exact (p : ReplyRequest) (n s ell : ℕ) (raw : Str)
    (hn : replayField p.1 0=encNat n) (hs : replayField p.1 2=encNat s)
    (he : replayField p.1 3=encNat ell) (hr : replayField p.1 7=raw) :
    requestInputWord p = inputBits n s ell raw p.2.2.2 := by
  unfold requestInputWord inputBits encodeInput
  rw [hn,hs,he,hr]
  dsimp only
  have hLabels : (List.range p.2.2.2.length).map
      (fun j => nativeWire (encNat n) raw j (p.2.2.2.getD j false)) =
      (tapeLabels (rawKey n raw) p.2.2.2).map List.ofFn := by
    apply List.ext_getElem
    · simp [tapeLabels]
    · intro j hj h'
      have hj' : j < p.2.2.2.length := by simpa using hj
      simp only [List.getElem_map,List.getElem_range,tapeLabels,List.getElem_mapIdx,
        List.getD_eq_getElem _ _ hj']
      rw [nativeWire_exact]
      rw [BeyondDS.decNat_encNat_checked]
  rw [hLabels]

theorem requestPlan_exact (p : ReplyRequest) (C : RestrictedDec.Circuit)
    (hC : RestrictedDec.decCircuit p.2.2.2 = some C)
    (he : BeyondDS.decNat (replayField p.1 3) ≤ (replayField p.1 13).length)
    (hs : BeyondDS.decNat (replayField p.1 2) ≤ (replayField p.1 13).length) :
    ((requestPlan p).1.map FixedTopology.interpret,(requestPlan p).2) =
      FixedTopology.compile (BeyondDS.decNat (replayField p.1 3))
        (BeyondDS.decNat (replayField p.1 2)) C := by
  let D : RestrictedDec.Circuit := ⟨(nativeCircuit p.2.2.2).1,(nativeCircuit p.2.2.2).2⟩
  rw [decCircuit_native] at hC
  change (if circuitAdmissible p.2.2.2 then some D else none) = some C at hC
  have hD : D=C := by split at hC <;> first | exact Option.some.inj hC | contradiction
  have hPair : nativeCircuit p.2.2.2=(C.gates,C.outs) := by
    change (D.gates,D.outs)=_
    rw [hD]
  unfold requestPlan
  rw [hPair]
  exact FixedTopology.nativePlan_exact (replayField p.1 13)
    (BeyondDS.decNat (replayField p.1 3)) (BeyondDS.decNat (replayField p.1 2)) C he hs

/-- On a legal replay command the native renderer evaluates the exact
compiled oracle circuit, with no additional choice of pads or nonce. -/
theorem renderRequest_exact (F : PRFFamily) (p : ReplyRequest) (challenge : Bool)
    (x : Str) (C : RestrictedDec.Circuit) (hC : RestrictedDec.decCircuit p.2.2.2=some C)
    (he : BeyondDS.decNat (replayField p.1 3) ≤ (replayField p.1 13).length)
    (hs : BeyondDS.decNat (replayField p.1 2) ≤ (replayField p.1 13).length)
    (hc : (requestPlan p).1.length ≤ (replayField p.1 13).length)
    (hx : x.length=BeyondDS.decNat (replayField p.1 3))
    (hu : 0 < x.length)
    (hX : x = if challenge then replayField p.2.1 2
      else boundedReplicate (replayField p.1 13) (BeyondDS.decNat (replayField p.1 3)) false) :
    let plan := FixedTopology.compile (BeyondDS.decNat (replayField p.1 3))
      (BeyondDS.decNat (replayField p.1 2)) C
    let job := requestJob p challenge
    let context := job.1.1
    let n := BeyondDS.decNat context.1
    let K := fullKey n context.2.2.2.1 context.2.1 context.2.2.1
    let O := fun addr => readLabel (n+1) (replayLookup addr job.1.2.2.2)
    renderRequest (prfWord F) p challenge =
      renderOracleCircuit (F n) context.2.2.2.2 K x plan.1 plan.2 job.1.2.1 job.1.2.2.1 O
        job.2.2.2.1 (readTables (n+1) plan.1.length job.2.2.1) := by
  let plan := FixedTopology.compile (BeyondDS.decNat (replayField p.1 3))
    (BeyondDS.decNat (replayField p.1 2)) C
  have hp := requestPlan_exact p C hC he hs
  have hGate : (requestPlan p).1.map FixedTopology.interpret=plan.1 := congrArg Prod.fst hp
  have hOut : (requestPlan p).2=plan.2 := congrArg Prod.snd hp
  have hLen : (requestPlan p).1.length=plan.1.length := by
    simpa using congrArg List.length hGate
  have hClear : requestClear p challenge=FixedTopology.run x ((requestPlan p).1.map FixedTopology.interpret) := by
    unfold requestClear
    rw [← hX,clearTape_exact]
  have hScope : FixedTopology.WellScoped x.length ((requestPlan p).1.map FixedTopology.interpret) := by
    rw [hGate,hx]
    exact (FixedTopology.compile_wellScoped _ _ C (hx ▸ hu)).1
  let job := requestJob p challenge
  let context := job.1.1
  have hBase : context.2.2.2.1 = BeyondDS.decNat (replayField p.1 3) := rfl
  dsimp only [renderRequest]
  change nativeHybridBits (prfWord F) job (requestPlan p).1 (requestPlan p).2 = _
  have hm := nativeHybridBits_exact F context.1 context.2.1 context.2.2.1 context.2.2.2.2 context.2.2.2.1
    job.1.2.1 job.1.2.2.1 job.1.2.2.2 x (requestPlan p).1 (requestPlan p).2
    job.2.2.2.1 job.2.2.1 job.2.2.2.2 hc hScope (hx.trans hBase.symm)
  have hJob : ((job.1,FixedTopology.run x ((requestPlan p).1.map FixedTopology.interpret),
      job.2.2.1,job.2.2.2.1,job.2.2.2.2) : RenderContext)=job := by
    rw [← hClear]
    rfl
  change nativeHybridBits (prfWord F)
    (job.1,FixedTopology.run x ((requestPlan p).1.map FixedTopology.interpret),
      job.2.2.1,job.2.2.2.1,job.2.2.2.2) (requestPlan p).1 (requestPlan p).2 = _ at hm
  rw [hJob] at hm
  simpa only [hGate,hOut,hLen] using hm

end PPSLattice.GarbRows

end FILE_GarbLocalReplies

section FILE_GarbGameBudgets

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows
open BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

private theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

private theorem untupAux_count_bound (cur w : Str) :
    (BeyondDS.untupAux cur w).length ≤ w.length := by
  match w with
  | [] => rfl
  | [_] => simp [BeyondDS.untupAux]
  | a :: b :: bits =>
    cases a <;> cases b
    · have h := untupAux_count_bound (false :: cur) bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound [] bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound cur bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound (true :: cur) bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
termination_by w.length

theorem activate_move_bound (A : RestrictedDec.Adversary) (n : ℕ) (st input : Str)
    (r : Str × Str) (hr : r ∈ (A.activate n st input).support) :
    r.1.length ≤ A.p.eval n ∧ r.2.length ≤ A.p.eval n := by
  obtain ⟨coin,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  simp [List.length_take]

theorem public_params_bound (move : Str) (j : ℕ) :
    BeyondDS.decNat ((BeyondDS.untup move).getD j []) ≤ move.length :=
  (BeyondDS.decNat_le_length _).trans (untup_field_length_le move j)

theorem decoded_circuit_outputs_le (code : Str) (C : RestrictedDec.Circuit)
    (h : RestrictedDec.decCircuit code=some C) : C.outs.length ≤ code.length := by
  unfold RestrictedDec.decCircuit at h
  dsimp only at h
  split at h
  · have h' := Option.some.inj h
    subst C
    have hb := (untupAux_count_bound [] ((BeyondDS.untup code).getD 1 [])).trans
        (untup_field_length_le code 1)
    simpa only [List.length_map,BeyondDS.untup] using hb
  · contradiction

theorem challenge_outputs_le (move : Str) (C : RestrictedDec.Circuit)
    (h : decGMove move=.circ (some C)) : C.outs.length ≤ move.length := by
  unfold decGMove at h
  dsimp only at h
  split at h
  · contradiction
  · contradiction
  · rename_i hTag
    exact (decoded_circuit_outputs_le _ C (GMove.circ.inj h)).trans
      (untup_field_length_le move 1)
  · contradiction

theorem compile_cells_le (s ell budget : ℕ) (C : RestrictedDec.Circuit)
    (hs : s ≤ budget) (he : ell ≤ budget) (hm : C.outs.length ≤ budget) :
    4*(FixedTopology.compile ell s C).1.length ≤ cellCap budget := by
  rw [FixedTopology.compile_gateCount,FixedTopology.baseGateCount_closedForm,cellCap]
  have h₁ : 2*ell+s+2 ≤ 4*budget+2 := by omega
  have h₂ : ell+s+1 ≤ 2*budget+1 := by omega
  exact Nat.mul_le_mul_left 4 (Nat.add_le_add (Nat.mul_le_mul hs h₁) (Nat.mul_le_mul h₂ hm))

end PPSLattice.GarbRows

end FILE_GarbGameBudgets

section FILE_HILLGuessCoins

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.HILLBridge

theorem two_pow_size_le (B : ℕ) : 2^B.size ≤ 2*(B+1) := by
  cases h : B.size with
  | zero => omega
  | succ k =>
    have hk : k < B.size := by rw [h]; omega
    have hb := Nat.lt_size.mp hk
    rw [pow_succ]
    omega

/-- Keeping the prefix of a uniformly random word gives the uniform law of the shorter
length, including an empty prefix. -/
theorem uniformDist_take {B k : ℕ} (h : k ≤ B) :
    (AvgPHETH.uniformDist B).map (List.take k) = AvgPHETH.uniformDist k := by
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  have hf : List.take k ∘ (List.ofFn : (Fin B → Bool) → Str) =
      List.ofFn ∘ (fun (r : Fin B → Bool) (i : Fin k) => r (Fin.castLE h i)) := by
    funext r
    exact UniformCoins.ofFn_take_prefix h r
  rw [hf,← PMF.map_comp,UniformCoins.map_prefix_of_le h]

end PPSLattice.HILLBridge

end FILE_HILLGuessCoins

section FILE_UniformBinaryIndex

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.HILLBridge

private theorem decBin_bound (w : Str) : decBin w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    change Nat.bit b (decBin bs) < 2^(bs.length+1)
    exact Nat.bit_lt_two_pow_succ_iff.mpr ih

private theorem fixedBits_as_ofFn (k d : ℕ) :
    List.ofFn (fun i : Fin d => k.testBit i.val) = AvoidPlast.fixedBits d k := by
  apply List.ext_getElem
  · simp [AvoidPlast.fixedBits]
  · intro i hi hj
    simp [AvoidPlast.fixedBits]

/-- Fixed-width little-endian decoding indexes exactly the fair coin sample space. -/
noncomputable def bitsIndex (d : ℕ) : (Fin d → Bool) ≃ Fin (2^d) := by
  let f : (Fin d → Bool) → Fin (2^d) := fun r =>
    ⟨decBin (List.ofFn r), by simpa using decBin_bound (List.ofFn r)⟩
  have hs : Function.Surjective f := by
    intro k
    refine ⟨fun i => k.val.testBit i.val,?_⟩
    apply Fin.ext
    exact (congrArg decBin (fixedBits_as_ofFn k.val d)).trans (decBin_fixedBits_of_lt d k.val k.isLt)
  apply Equiv.ofBijective f
  exact (Fintype.bijective_iff_surjective_and_card f).2 ⟨hs,by simp⟩

theorem bitsIndex_value (d : ℕ) (r : Fin d → Bool) :
    (bitsIndex d r).val = decBin (List.ofFn r) := rfl

theorem uniform_decBin (d : ℕ) :
    (AvgPHETH.uniformDist d).map decBin = (PMF.uniformOfFintype (Fin (2^d))).map Fin.val := by
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  have he : decBin ∘ List.ofFn = Fin.val ∘ bitsIndex d := by
    funext r
    exact (bitsIndex_value d r).symm
  rw [he,← PMF.map_comp,UniformCoins.map_equiv]

end PPSLattice.HILLBridge

end FILE_UniformBinaryIndex

section FILE_GarbChallengeSplit

set_option autoImplicit false
set_option maxHeartbeats 2600000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem fallbackBefore_not_request {n : ℕ} (q : ChallengeStop n) :
    Sum.inr q ∉ (fallbackBefore n).support := by
  unfold fallbackBefore
  intro h
  obtain ⟨b,_,hb⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  contradiction

theorem fallbackBefore_bind_false (n : ℕ) (H : ChallengeStop n → PMF Bool) :
    (fallbackBefore n).bind (fun q => q.elim (fun _ => PMF.pure false) H) = PMF.pure false := by
  simp only [fallbackBefore,PMF.bind_map,Function.comp_def,Sum.elim_inl,PMF.bind_const]

end PPSLattice.GarbRows

end FILE_GarbChallengeSplit

section FILE_GarbNativeRequests

set_option autoImplicit false
set_option maxHeartbeats 1550000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

abbrev PadReq := Str × ℕ × Row × Bool

theorem batchRequests_exact (clock : Str) (nonces : List Str) (gateCap : ℕ) (h : gateCap ≤ clock.length) :
    batchRequests clock nonces gateCap =
      (nonces.product ((List.range gateCap).product allPorts)).map
        (fun p : PadReq => padAddress p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rw [batchRequests,boundedRange_of_le _ _ h]
  apply List.map_congr_left
  intro a ha
  obtain ⟨_,hg⟩ := List.mem_product.mp ha
  obtain ⟨hGate,_⟩ := List.mem_product.mp hg
  have hIx := (List.mem_range.mp hGate).le.trans h
  rw [boundedReplicate_of_le _ _ _ hIx]
  rfl

theorem batchRequests_length (clock : Str) (nonces : List Str) (gateCap : ℕ) (h : gateCap ≤ clock.length) :
    (batchRequests clock nonces gateCap).length = nonces.length*gateCap*8 := by
  rw [batchRequests_exact clock nonces gateCap h]
  have hLen {α β : Type} (l : List α) (r : List β) :
      (l.product r).length=l.length*r.length := List.length_product _ _
  simp only [List.length_map,hLen,List.length_range]
  rw [show allPorts.length=8 by decide,Nat.mul_assoc]

end PPSLattice.GarbRows

end FILE_GarbNativeRequests

section FILE_GarbIdealBatch

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

/-- The batch order is nonce-major, then gate-major, then row and input port. -/
def allPadIndices (k g : ℕ) : List (PadIndex k g) :=
  (List.ofFn id : List (Fin k)).product
    ((List.ofFn id : List (Fin g)).product
      (([(false,false),(false,true),(true,false),(true,true)] : List Row).product [false,true]))

@[simp] theorem mem_allPadIndices {k g : ℕ} (i : PadIndex k g) : i ∈ allPadIndices k g := by
  rcases i with ⟨nonce,gate,⟨first,second⟩,port⟩
  have hm {a : ℕ} (j : Fin a) : j ∈ (List.ofFn id : List (Fin a)) := List.mem_ofFn.mpr ⟨j,rfl⟩
  exact List.mem_product.mpr ⟨hm nonce,List.mem_product.mpr ⟨hm gate, by
    cases first <;> cases second <;> cases port <;> decide⟩⟩

private theorem map_product_indices {α β γ δ : Type*} (s : List α) (t : List β)
    (f : α → γ) (h : β → δ) :
    (s.product t).map (fun p => (f p.1, h p.2)) = (s.map f).product (t.map h) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change ((t.map fun b => (a,b)) ++ s.product t).map (fun p => (f p.1, h p.2)) =
      ((t.map h).map fun b => (f a,b)) ++ (s.map f).product (t.map h)
    simp only [List.map_append,List.map_map,ih,Function.comp_def]

theorem batchRequests_indexed {n k g : ℕ} (clock : Str) (nonces : Fin k → Label n)
    (hCap : g ≤ clock.length) :
    batchRequests clock (List.ofFn (fun i => List.ofFn (nonces i))) g =
      (allPadIndices k g).map (indexedAddress nonces) := by
  let rows : List (Row × Bool) :=
    ([(false,false),(false,true),(true,false),(true,true)] : List Row).product [false,true]
  let nonceWord (i : Fin k) := List.ofFn (nonces i)
  have hn : List.ofFn nonceWord = (List.ofFn id : List (Fin k)).map nonceWord := by
    simp
  have hg : List.range g = (List.ofFn id : List (Fin g)).map Fin.val := by
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  have hInner : ((List.range g).product rows) =
      (((List.ofFn id : List (Fin g)).product rows).map
        (fun p => (p.1.val,p.2))) := by
    rw [hg]
    simpa only [List.map_id,id_eq] using
      (map_product_indices (List.ofFn id : List (Fin g)) rows Fin.val id).symm
  rw [batchRequests_exact _ _ _ hCap]
  change (((List.ofFn nonceWord).product ((List.range g).product rows)).map
    fun p : PadReq => padAddress p.1 p.2.1 p.2.2.1 p.2.2.2) = _
  rw [hn,hInner,← map_product_indices,List.map_map]
  rfl

end PPSLattice.GarbRows

end FILE_GarbIdealBatch

section FILE_GarbIdealIndexedRender

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.GarbRows

open UniformPRF

theorem oracleHybridTable_congr_addresses {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate) (j : ℕ) (side : Bool)
    (O₀ O₁ : Str → Label (n+1)) (cut : ℕ) (i : Fin gs.length) (R : Table (n+1))
    (hOracle : ∀ r p, O₀ (padAddress nonce i.val r p) = O₁ (padAddress nonce i.val r p)) :
    oracleHybridTable F nonce K x gs j side O₀ cut i R =
      oracleHybridTable F nonce K x gs j side O₁ cut i R := by
  funext r
  unfold oracleHybridTable
  split
  · rfl
  · unfold realOracleRow addressedPad
    simp only [hOracle r false,hOracle r true]

end PPSLattice.GarbRows

end FILE_GarbIdealIndexedRender

section FILE_GarbMarkedCut

set_option autoImplicit false
set_option maxHeartbeats 1900000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem rowNumber_roundtrip (cut : ℕ) :
    rowNumber (rowOfNumber cut) = cut%4 := by
  have hLen : cut%4 < 4 := Nat.mod_lt _ (by decide)
  have h₂ : cut%2 = (cut%4)%2 := by omega
  unfold rowOfNumber rowNumber
  rw [h₂]
  interval_cases cut%4 <;> decide

theorem cellNumber_roundtrip (cut : ℕ) :
    cellNumber (cut/4) (rowOfNumber cut) = cut := by
  unfold cellNumber
  rw [rowNumber_roundtrip]
  omega

theorem electedKey_spec {n : ℕ} (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate)
    (cut : ℕ) (hs : FixedTopology.WellScoped x.length gs) (w : ℕ) (side : Bool)
    (h : electedKey K x gs cut=some (w,side)) :
    w < x.length+gs.length ∧
    (FixedTopology.run x gs).getD w false ≠ side ∧
    (∀ (i : Fin gs.length) (r : Row), w=x.length+i.val → cellNumber i.val r < cut) := by
  by_cases hGate : cut/4<gs.length
  · let i : Fin gs.length := ⟨cut/4,hGate⟩
    let r := rowOfNumber cut
    let chosen := portKeyAt K gs i r (hiddenPortAt K x gs i r)
    unfold electedKey at h
    rw [dif_pos hGate] at h
    change (if r ≠ activeRowAt K x gs i then some chosen else none) = _ at h
    by_cases hr : r ≠ activeRowAt K x gs i
    · have he : chosen=(w,side) := by simpa only [if_pos hr,Option.some.injEq] using h
      have hi := (hiddenPortAt_spec K x gs i r hs hr).1
      change chosen.1 < x.length+i.val at hi
      have hFull := oracleTargetInvariant K x gs i r hs hr
      change (FixedTopology.run x gs).getD chosen.1 false ≠ chosen.2 ∧ _ at hFull
      have hw : chosen.1=w := congrArg Prod.fst he
      have hb : chosen.2=side := congrArg Prod.snd he
      have hI := i.isLt
      refine ⟨by omega,by simpa only [hw,hb] using hFull.1,?_⟩
      intro q row hEq
      have hEarlier := hFull.2 q row (hw.trans hEq)
      change cellNumber q.val row < cellNumber (cut/4) (rowOfNumber cut) at hEarlier
      simpa only [cellNumber_roundtrip] using hEarlier
    · simp [hr] at h
  · simp [electedKey,hGate] at h

end PPSLattice.GarbRows

end FILE_GarbMarkedCut

section FILE_GarbLocalTargetExact

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace PPSLattice.GarbRows

/-- The executable guard selects the hidden key elected by the semantic hybrid. -/
theorem checkTarget_exact (p : ReplyRequest)
    (h : FixedTopology.WellScoped (replayField p.2.1 2).length
      ((requestPlan p).1.map FixedTopology.interpret)) :
    let base := requestBase p true
    let keys := fullKey (BeyondDS.decNat base.1) base.2.2.2.1 base.2.1 base.2.2.1
    let chosen := requestOracle p true
    checkTarget p = decide (electedKey keys (replayField p.2.1 2)
      ((requestPlan p).1.map FixedTopology.interpret) (requestCut p) = some (chosen.2.1,chosen.2.2.1)) := by
  let base := requestBase p true
  let keys := fullKey (BeyondDS.decNat base.1) base.2.2.2.1 base.2.1 base.2.2.1
  let chosen := requestOracle p true
  let gs := (requestPlan p).1
  let G := gs.map FixedTopology.interpret
  let cut := requestCut p
  let x := replayField p.2.1 2
  let r := rowOfNumber cut
  let i := cut/4
  have hClear : requestClear p true = FixedTopology.run x G := by
    unfold requestClear x G gs
    simp only [if_true,clearTape_exact]
  change (decide (i<gs.length) &&
      (nativeTarget base (requestClear p true) (gs.getD i (0,0,0)) r).1 &&
      decide ((nativeTarget base (requestClear p true) (gs.getD i (0,0,0)) r).2.2.1=chosen.2.1) &&
      decide ((nativeTarget base (requestClear p true) (gs.getD i (0,0,0)) r).2.2.2=chosen.2.2.1)) =
    decide (electedKey keys x G cut = some (chosen.2.1,chosen.2.2.1))
  have hLen : G.length = gs.length := List.length_map _
  by_cases hi : i<gs.length
  · have hI : i < G.length := hLen.symm ▸ hi
    let index : Fin gs.length := ⟨i,hi⟩
    let which : Fin G.length := ⟨i,hI⟩
    let port := hiddenPortAt keys x G which r
    let key := portKeyAt keys G which r port
    have hSel : nativeTarget base (requestClear p true) (gs.getD i (0,0,0)) r =
        (decide (r ≠ activeRowAt keys x G which),port,key.1,key.2) := by
      rw [hClear,List.getD_eq_getElem gs (0,0,0) hi]
      exact nativeTarget_exact base.1 base.2.1 base.2.2.1 base.2.2.2.2
        base.2.2.2.1 x gs index r h
    have hElection : electedKey keys x G cut =
        if r ≠ activeRowAt keys x G which then some key else none := by
      unfold electedKey
      exact dif_pos hI
    rw [hSel,hElection]
    apply Bool.eq_iff_iff.mpr
    by_cases hr : r ≠ activeRowAt keys x G which
    · rw [if_pos hr]
      simp [hi,hr,Prod.ext_iff]
    · rw [if_neg hr]
      simp [hr]
  · have hI : ¬ i < G.length := hLen.symm ▸ hi
    have hElection : electedKey keys x G cut = none := dif_neg hI
    simp [hi,hElection]

end PPSLattice.GarbRows

end FILE_GarbLocalTargetExact

section FILE_GarbLocalReplayActions

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- The controller chooses a reply kind and its body before receiving that reply.
The resume function retains only the local state needed to build the next frame. -/
inductive LocalReplayAction
  | noReply (frame : ReactiveTape.Frame)
  | input (body : Str) (resume : Str → ReactiveTape.Frame)
  | aux (body : Str) (resume : Str → ReactiveTape.Frame)
  | challenge (body : Str) (resume : Bool × Str → ReactiveTape.Frame)

def LocalReplayAction.interpret (R : ReplayReplies) (ctx frame coins : Str) :
    LocalReplayAction → ReactiveTape.Frame
  | .noReply result => result
  | .input body resume => resume (R.input (ctx,frame,coins,body))
  | .aux body resume => resume (R.aux (ctx,frame,coins,body))
  | .challenge body resume => resume (R.challenge (ctx,frame,coins,body))

private def actionNext (phase index x st reply : Str) : ReactiveTape.Frame :=
  (false,false,replayFrame phase (true::index) x st reply)

private def actionFinish (hit bit : Bool) : ReactiveTape.Frame := (true,hit && bit,[])

private def actionCircuitOK (capField code : Str) : Bool :=
  circuitAdmissible code && decide ((nativeCircuit code).1.length ≤ BeyondDS.decNat capField)

/-- Only the six public controller fields, current frame, and current fair block
are used to make the decision. The reply policies are applied separately. -/
def classifyReplayFields (machine : Str → Str)
    (security limit cap width wireField sideField frame coins : Str) : LocalReplayAction :=
  let phaseWord := replayField frame 0
  let phase := BeyondDS.decNat phaseWord
  let index := replayField frame 1
  let x := replayField frame 2
  let budget := BeyondDS.decNat limit
  let out := machine (BeyondDS.tup [security,replayField frame 3,replayField frame 4,coins.take budget])
  let st := (replayField out 0).take budget
  let move := (replayField out 1).take budget
  let tag := moveTag (replayField move 0)
  let body := replayField move 1
  let hit := decide (phase=2)
  let fallback := (coins.drop budget).head?.getD false
  if budget ≤ BeyondDS.decNat index then .noReply (actionFinish hit fallback) else
  if tag=0 then
    if actionCircuitOK cap body then .aux body (actionNext phaseWord index x st)
    else .noReply (actionNext phaseWord index x st [])
  else if tag=1 then
    let ell := BeyondDS.decNat width
    let wire := BeyondDS.decNat wireField
    let side := sideField.head?.getD false
    if phase=0 ∧ body.length=ell then
      if wire < ell ∧ body.getD wire false=side then .noReply (actionFinish false false)
      else .input body (actionNext (encNat 1) index body st)
    else .noReply (actionFinish hit fallback)
  else if tag=2 then
    if phase=1 ∧ actionCircuitOK cap body = true then
      .challenge body (fun response =>
        if response.1 then actionNext (encNat 2) index x st response.2
        else actionFinish false false)
    else .noReply (actionFinish hit fallback)
  else
    if phase=2 then .noReply (actionFinish true (body.head?.getD false))
    else .noReply (actionFinish false fallback)

def classifyLocalReplay (machine : Str → Str) (ctx frame coins : Str) : LocalReplayAction :=
  classifyReplayFields machine (replayField ctx 0) (replayField ctx 1) (replayField ctx 2)
    (replayField ctx 3) (replayField ctx 4) (replayField ctx 5) frame coins

theorem classifyLocalReplay_congr_context (machine : Str → Str) (ctx ctx' frame coins : Str)
    (h : ∀ j < 6, replayField ctx j = replayField ctx' j) :
    classifyLocalReplay machine ctx frame coins = classifyLocalReplay machine ctx' frame coins := by
  unfold classifyLocalReplay
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)]

private theorem interpret_ite (R : ReplayReplies) (ctx frame coins : Str)
    (p : Prop) [Decidable p] (a b : LocalReplayAction) :
    (if p then a else b).interpret R ctx frame coins =
      if p then a.interpret R ctx frame coins else b.interpret R ctx frame coins :=
  apply_ite (LocalReplayAction.interpret R ctx frame coins) p a b

theorem interpret_classifyLocalReplay (machine : Str → Str) (R : ReplayReplies)
    (ctx frame coins : Str) :
    (classifyLocalReplay machine ctx frame coins).interpret R ctx frame coins =
      localReplayStep machine R (ctx,frame,coins) := by
  simp only [classifyLocalReplay,classifyReplayFields,localReplayStep,interpret_ite]
  simp only [LocalReplayAction.interpret]
  refine if_congr Iff.rfl rfl ?_
  refine if_congr Iff.rfl ?_ rfl
  exact (apply_ite _ _ _ _).symm

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity

theorem actionCircuitOK_encNat (s : ℕ) (body : Str) :
    actionCircuitOK (encNat s) body =
      (circuitAdmissible body && decide ((nativeCircuit body).1.length ≤ s)) := by
  simp only [actionCircuitOK,BeyondDS.decNat_encNat_checked]

theorem actionNext_eq_frame (phase index x st reply : Str) :
    actionNext phase index x st reply=(false,false,replayFrame phase (true::index) x st reply) := rfl

theorem actionFinish_eq_frame (hit bit : Bool) :
    actionFinish hit bit=(true,hit && bit,[]) := rfl

end PPSLattice.GarbRows

end FILE_GarbLocalReplayActions

section FILE_LWEPublicEntropy

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem iidVec_uniformOfFintype {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    iidVec (PMF.uniformOfFintype α) n = PMF.uniformOfFintype (Fin n → α) := by
  classical
  induction n with
  | zero =>
    ext w
    simp [iidVec, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    ext w
    rw [iidVec, PMF.bind_apply, tsum_eq_single (w 0)]
    · have hc : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (w 0) : (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm :
          ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons (w 0))) w =
            iidVec (PMF.uniformOfFintype α) n (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w]
        exact map_apply_at_of_injective _ _ hc _
      rw [hm, ih, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv] <;> simp [mul_comm]
    · intro a ha
      have hz : ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons a)) w = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hw
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        apply ha
        simpa only [Fin.cons_zero] using congrFun hv 0
      rw [hz, mul_zero]

end PPSLattice

end FILE_LWEPublicEntropy

section FILE_LWEFairCoinBlocks

set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity

theorem uniformDist_support_length (n : ℕ) {xs : Str} (hx : xs ∈ (AvgPHETH.uniformDist n).support) :
    xs.length = n := by
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  simp

theorem uniformDist_zero : AvgPHETH.uniformDist 0 = PMF.pure [] := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype, iidVec, PMF.pure_map]
  rfl

theorem uniformDist_succ (n : ℕ) :
    AvgPHETH.uniformDist (n+1) =
      (PMF.uniformOfFintype Bool).bind fun b => (AvgPHETH.uniformDist n).map (List.cons b) := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype (α:=Bool) (n+1), iidVec, PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp, PMF.map_comp, iidVec_uniformOfFintype]
  congr 1
  funext v
  simp [List.ofFn_succ]

/-- Concatenation of independent fair tapes is uniform on the sum of their lengths. -/
theorem uniformDist_append (m n : ℕ) :
    (AvgPHETH.uniformDist m).bind (fun a => (AvgPHETH.uniformDist n).map (a ++ ·)) =
      AvgPHETH.uniformDist (m+n) := by
  induction m with
  | zero =>
    simp only [uniformDist_zero, Nat.zero_add, PMF.pure_bind, List.nil_append]
    exact PMF.map_id _
  | succ m ih =>
    rw [uniformDist_succ, PMF.bind_bind, Nat.succ_add, uniformDist_succ]
    congr 1
    funext c
    rw [PMF.bind_map, ← ih, PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp]
    rfl

/-- Taking a prefix of a longer fair tape gives exactly the shorter fair-tape law. -/
theorem uniformDist_take (m n : ℕ) (hm : m ≤ n) :
    (AvgPHETH.uniformDist n).map (List.take m) = AvgPHETH.uniformDist m := by
  induction m generalizing n with
  | zero =>
    change (AvgPHETH.uniformDist n).map (Function.const Str []) = AvgPHETH.uniformDist 0
    rw [PMF.map_const, uniformDist_zero]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [uniformDist_succ, uniformDist_succ, PMF.map_bind]
      congr 1
      funext b
      rw [PMF.map_comp, ← ih n (by omega), PMF.map_comp]
      rfl

end PPSLattice

end FILE_LWEFairCoinBlocks

section FILE_GarbReplayTapeProduct

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.GarbRows

/-- Read consecutive fields of publicly specified lengths. Later tape bits are unused. -/
def splitFixedTape : List ℕ → Str → List Str
  | [], _ => []
  | k::ks, tape => tape.take k :: splitFixedTape ks (tape.drop k)

/-- The ordered product law whose coordinates are the specified fair tapes. -/
noncomputable def fixedTapeProduct : List ℕ → PMF (List Str)
  | [] => PMF.pure []
  | k::ks => (AvgPHETH.uniformDist k).bind fun w => (fixedTapeProduct ks).map (w::·)

private theorem tapeBind_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]

/-- Consecutive fields of a longer fair tape have independent fair laws at their
specified lengths. This includes zero-width fields and ignores any suffix. -/
theorem splitFixedTape_law (widths : List ℕ) (total : ℕ) (h : widths.sum ≤ total) :
    (AvgPHETH.uniformDist total).map (splitFixedTape widths) = fixedTapeProduct widths := by
  induction widths generalizing total with
  | nil =>
    change (AvgPHETH.uniformDist total).map (Function.const Str []) = PMF.pure []
    exact PMF.map_const _ _
  | cons k ks ih =>
    have ht : k + (total - k) = total := by simp only [List.sum_cons] at h; omega
    have hTail : ks.sum ≤ total - k := by simp only [List.sum_cons] at h; omega
    rw [← ht,← uniformDist_append,PMF.map_bind,fixedTapeProduct,← ih _ hTail]
    apply tapeBind_support
    intro w hw
    simp only [PMF.map_comp,Function.comp_def]
    congr 1
    funext r
    have hWidth := uniformDist_support_length k hw
    change (w++r).take k :: splitFixedTape ks ((w++r).drop k) = w :: splitFixedTape ks r
    rw [List.take_left' hWidth,List.drop_left' hWidth]

/-- The exact eight field sizes consumed by the native garbling prelude. -/
def replayTapeWidths (A : RestrictedDec.Adversary) (n : ℕ) : List ℕ :=
  let p := A.p.eval n
  let G := cellCap p/4
  [p,cellBits A n,wireSideBits A n,n*p,(2*n+1)*p,(2*n+1)*G,4*(n+1)*G,(p+1)*(p+1+(2*n+1)*G)]

structure ReplayTapeParts where
  announcement : Str
  cellGuess : Str
  slotGuess : Str
  nonceTape : Str
  setupTape : Str
  keyTape : Str
  rowTape : Str
  localTape : Str

/-- Collect the exact named fields of the native garbling prelude. -/
def splitReplayTape (A : RestrictedDec.Adversary) (n : ℕ) (tape : Str) : ReplayTapeParts :=
  let fields := splitFixedTape (replayTapeWidths A n) tape
  ⟨fields.getD 0 [],fields.getD 1 [],fields.getD 2 [],fields.getD 3 [],
    fields.getD 4 [],fields.getD 5 [],fields.getD 6 [],fields.getD 7 []⟩

/-- Eight independent fair inputs to the garbling prelude, before any semantic
interpretation of announcement, guesses, nonce pool or wire keys. -/
noncomputable def replayTapeProduct (A : RestrictedDec.Adversary) (n : ℕ) : PMF ReplayTapeParts :=
  let p := A.p.eval n
  let G := cellCap p/4
  (AvgPHETH.uniformDist p).bind fun a =>
    (AvgPHETH.uniformDist (cellBits A n)).bind fun c =>
    (AvgPHETH.uniformDist (wireSideBits A n)).bind fun s =>
    (AvgPHETH.uniformDist (n*p)).bind fun ns =>
    (AvgPHETH.uniformDist ((2*n+1)*p)).bind fun ks =>
    (AvgPHETH.uniformDist ((2*n+1)*G)).bind fun kw =>
    (AvgPHETH.uniformDist (4*(n+1)*G)).bind fun rs =>
    (AvgPHETH.uniformDist ((p+1)*(p+1+(2*n+1)*G))).map fun loc =>
      ⟨a,c,s,ns,ks,kw,rs,loc⟩

theorem splitReplayTape_law (A : RestrictedDec.Adversary) (n total : ℕ)
    (h : (replayTapeWidths A n).sum ≤ total) :
    (AvgPHETH.uniformDist total).map (splitReplayTape A n) = replayTapeProduct A n := by
  let assemble (f : List Str) : ReplayTapeParts :=
    ⟨f.getD 0 [],f.getD 1 [],f.getD 2 [],f.getD 3 [],f.getD 4 [],f.getD 5 [],f.getD 6 [],f.getD 7 []⟩
  change (AvgPHETH.uniformDist total).map (assemble ∘ splitFixedTape (replayTapeWidths A n)) = _
  rw [← PMF.map_comp,splitFixedTape_law _ _ h]
  simp [replayTapeWidths,replayTapeProduct,fixedTapeProduct,PMF.map_bind,assemble,PMF.pure_map]
  rfl

/-- The other seven fields use the same cumulative offsets as `prepareReplay`. -/
theorem splitReplayTape_offsets (A : RestrictedDec.Adversary) (n : ℕ) (tape : Str) :
    let p := A.p.eval n
    let G := cellCap p/4
    let ce := cellBits A n
    let we := wireSideBits A n
    let nonceOffset := p+ce+we
    let setupOffset := nonceOffset+n*p
    let keyOffset := setupOffset+(2*n+1)*p
    let rowOffset := keyOffset+(2*n+1)*G
    let localOffset := rowOffset+4*(n+1)*G
    splitReplayTape A n tape =
      ⟨tape.take p,(tape.drop p).take ce,(tape.drop (p+ce)).take we,
        (tape.drop nonceOffset).take (n*p),(tape.drop setupOffset).take ((2*n+1)*p),
        (tape.drop keyOffset).take ((2*n+1)*G),(tape.drop rowOffset).take (4*(n+1)*G),
        (tape.drop localOffset).take ((p+1)*(p+1+(2*n+1)*G))⟩ := by
  simp only [splitReplayTape,replayTapeWidths,splitFixedTape,List.getD_cons_zero,List.getD_cons_succ,
    List.drop_drop]

end PPSLattice.GarbRows

end FILE_GarbReplayTapeProduct

section FILE_GarbNativeNonceReservoirLite

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

private theorem map_tape_support {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  rw [PMF.map_apply,PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]

private theorem bind_tape_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]

private theorem decodeNonceWidth (n : ℕ) : BeyondDS.decNat (encNat n) = n := by
  induction n <;> simp [BeyondDS.decNat,encNat]

/-- A public width and enough tape positions determine the exact fixed batch. -/
theorem nonceWords_of_length (n count : ℕ) (raw : Str) (h : count ≤ raw.length) :
    nonceWords (encNat n) count raw = (List.range count).map (fun i => (raw.drop (n*i)).take n) := by
  unfold nonceWords
  rw [decodeNonceWidth,boundedRange_of_le _ _ h]

private theorem nonceWords_prepend (n count : ℕ) (u v : Str) (hu : u.length = n)
    (hn : 1 ≤ n) (hCount : count ≤ v.length) :
    nonceWords (encNat n) (count+1) (u++v) = u :: nonceWords (encNat n) count v := by
  rw [nonceWords_of_length _ _ _ (by simp; omega),nonceWords_of_length _ _ _ hCount]
  simp only [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.mul_zero,List.drop_zero,List.take_left' hu]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hDrop : (u++v).drop (n*(i+1)) = v.drop (n*i) := by
    rw [show n*(i+1) = u.length+n*i by rw [Nat.mul_succ,hu]; omega,← List.drop_drop,List.drop_left]
  simp only [Function.comp_def,Nat.succ_eq_add_one,hDrop]

private theorem nonceSupply_wire_succ (n count : ℕ) :
    (nonceSupply n (count+1)).map (List.map List.ofFn) =
      (AvgPHETH.uniformDist n).bind fun u =>
        ((nonceSupply n count).map (List.map List.ofFn)).map (u :: ·) := by
  simp only [nonceSupply,AvgPHETH.uniformDist,PMF.map,PMF.bind_bind,PMF.pure_bind,Function.comp_def,List.map_cons]
  exact PMF.bind_comm _ _ _

/-- For positive security width, native nonce words have the exact fair reservoir law. -/
theorem nonceWords_law (n count : ℕ) (hn : 1 ≤ n) :
    (AvgPHETH.uniformDist (n*count)).map (nonceWords (encNat n) count) =
      (nonceSupply n count).map (List.map List.ofFn) := by
  induction count with
  | zero => simp [nonceWords,boundedRange,uniformDist_zero,nonceSupply,PMF.pure_map]
  | succ count ih =>
    rw [Nat.mul_succ,Nat.add_comm (n*count) n,← uniformDist_append,PMF.map_bind,nonceSupply_wire_succ,← ih]
    apply bind_tape_support
    intro u hu
    simp only [PMF.map_comp,Function.comp_def]
    apply map_tape_support
    intro v hv
    apply nonceWords_prepend n count u v (uniformDist_support_length n hu) hn
    rw [uniformDist_support_length (n*count) hv]
    exact Nat.le_mul_of_pos_left count hn

end PPSLattice.GarbRows

end FILE_GarbNativeNonceReservoirLite

section FILE_GarbNativeNonceGuard

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

/-- The native guard accepts exactly when the nonce list has no collision. -/
theorem wireNodup_eq (xs : List Str) : wireNodup xs = true ↔ xs.Nodup := by
  unfold wireNodup
  rw [List.all_eq_true,List.nodup_iff_injective_get]
  constructor
  · intro h i j he
    have hi := h i.val (List.mem_range.mpr i.isLt)
    have hij := (List.all_eq_true.mp hi) j.val (List.mem_range.mpr j.isLt)
    have hWords : xs.getD i.val [] = xs.getD j.val [] := by
      rw [List.getD_eq_getElem _ _ i.isLt,List.getD_eq_getElem _ _ j.isLt]
      exact he
    apply Fin.ext
    simpa only [comparePositions,hWords,decide_true,Bool.not_true,Bool.or_false,decide_eq_true_eq] using hij
  · intro h i hi
    rw [List.all_eq_true]
    intro j hj
    by_cases he : i=j
    · simp [comparePositions,he]
    · have hWords : xs.getD i [] ≠ xs.getD j [] := by
        intro hw
        let a := (⟨i,List.mem_range.mp hi⟩ : Fin xs.length)
        let b := (⟨j,List.mem_range.mp hj⟩ : Fin xs.length)
        apply he
        have hAB : xs.get a = xs.get b := by
          rw [List.getD_eq_getElem _ _ a.isLt,List.getD_eq_getElem _ _ b.isLt] at hw
          exact hw
        exact congrArg (fun z : Fin xs.length => z.val) (h hAB)
      simp only [comparePositions,he,hWords,decide_false,Bool.not_false,Bool.false_or]

end PPSLattice.GarbRows

end FILE_GarbNativeNonceGuard

section FILE_GarbNativeAnnouncement

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem canonicalAnnouncement_exact (r : Str × Str) :
    canonicalAnnouncement r = (r.1,encNat (BeyondDS.decNat ((BeyondDS.untup r.2).getD 0 [])),
      encNat (BeyondDS.decNat ((BeyondDS.untup r.2).getD 1 []))) := by
  simp [canonicalAnnouncement,announceField]

private theorem decodeAnnouncementWidth (n : ℕ) : BeyondDS.decNat (encNat n) = n := by
  induction n <;> simp [BeyondDS.decNat,encNat]

/-- Truncating the large tape recovers the exact activation law, including the
same public headers on malformed first moves. -/
theorem prepareAnnouncement_law (A : RestrictedDec.Adversary) (n tape : ℕ) (h : A.p.eval n ≤ tape) :
    (AvgPHETH.uniformDist tape).map (fun r => prepareAnnouncement A (encNat n,r)) =
      (A.activate n [] (BeyondDS.tup [])).map canonicalAnnouncement := by
  let body (r : Str) : Str × Str :=
    let y := A.f (BeyondDS.tup [encNat n,[],BeyondDS.tup [],r])
    ((announceField 0 y).take (A.p.eval n),(announceField 1 y).take (A.p.eval n))
  have hb : (fun r => prepareAnnouncement A (encNat n,r)) =
      canonicalAnnouncement ∘ body ∘ List.take (A.p.eval n) := by
    funext r
    simp [prepareAnnouncement,firstAnnouncementStep,decodeAnnouncementWidth,body]
  rw [hb,← PMF.map_comp,← PMF.map_comp,uniformDist_take _ _ h]
  unfold AvgPHETH.uniformDist RestrictedDec.Adversary.activate
  simp only [PMF.map_comp,Function.comp_def,body,announceField]

/-- Both announced dimensions are bounded by the trimmed original move, and the
canonical unary encodings add only their final separator bit. -/
theorem prepareAnnouncement_bounds (A : RestrictedDec.Adversary) (n : ℕ) (tape : Str) :
    let a := prepareAnnouncement A (encNat n,tape)
    a.1.length ≤ A.p.eval n ∧ a.2.1.length ≤ A.p.eval n+1 ∧ a.2.2.length ≤ A.p.eval n+1 := by
  let R := firstAnnouncementStep A (encNat n,tape)
  have hState : R.1.length ≤ A.p.eval n := by
    unfold R firstAnnouncementStep
    simp only [decodeAnnouncementWidth]
    exact List.length_take_le _ _
  have hMove : R.2.length ≤ A.p.eval n := by
    unfold R firstAnnouncementStep
    simp only [decodeAnnouncementWidth]
    exact List.length_take_le _ _
  have hField (i : ℕ) : BeyondDS.decNat ((BeyondDS.untup R.2).getD i []) ≤ A.p.eval n :=
    (BeyondDS.decNat_le_length _).trans ((BeyondDS.untup_field_length_le _ _).trans hMove)
  change (canonicalAnnouncement R).1.length ≤ A.p.eval n ∧
     (canonicalAnnouncement R).2.1.length ≤ A.p.eval n+1 ∧ (canonicalAnnouncement R).2.2.length ≤ A.p.eval n+1
  rw [canonicalAnnouncement_exact]
  refine ⟨hState,?_,?_⟩
  · simpa [encNat] using Nat.succ_le_succ (hField 0)
  · simpa [encNat] using Nat.succ_le_succ (hField 1)

/-- The initial announcement depends only on the adversary's reserved prefix. -/
theorem prepareAnnouncement_take_prefix (A : RestrictedDec.Adversary) (nField raw : Str) :
    prepareAnnouncement A (nField,raw.take (A.p.eval (BeyondDS.decNat nField))) =
      prepareAnnouncement A (nField,raw) := by
  simp only [prepareAnnouncement,firstAnnouncementStep,List.take_take,min_self]

end PPSLattice.GarbRows

end FILE_GarbNativeAnnouncement

section FILE_GarbReplayFrameSizes

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

private theorem selfDelim_length_at (w : Str) : (BeyondDS.selfDelim w).length = 2*w.length+2 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [BeyondDS.selfDelim,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

theorem replayTuple_length (fs : List Str) :
    (BeyondDS.tup fs).length = (fs.map (fun w : Str => 2*w.length+2)).sum := by
  induction fs with
  | nil => rfl
  | cons w fs ih =>
    change (BeyondDS.selfDelim w ++ BeyondDS.tup fs).length = _
    simp only [List.length_append,selfDelim_length_at,List.map_cons,List.sum_cons,ih]

theorem replayFrame_length (phase cursor input state reply : Str) :
    (replayFrame phase cursor input state reply).length =
      2*(phase.length+cursor.length+input.length+state.length+reply.length)+10 := by
  unfold replayFrame
  rw [replayTuple_length]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

private theorem flatten_mapIdx_bound {α : Type} (f : ℕ → α → Str) (xs : List α) (width : ℕ)
    (h : ∀ i a, (f i a).length ≤ width) :
    (xs.mapIdx f).flatten.length ≤ width*xs.length := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapIdx_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
    exact Nat.add_le_add (h 0 x) (ih (fun i => f (i+1)) (fun i a => h (i+1) a)) |>.trans (by omega)

private theorem flatten_map_bound {α : Type} (f : α → Str) (xs : List α) (width : ℕ)
    (h : ∀ a, (f a).length ≤ width) :
    (xs.map f).flatten.length ≤ width*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add (h x) ih).trans (by omega)

theorem nativeWire_replay_length (nField raw : Str) (j : ℕ) (b : Bool) :
    (nativeWire nField raw j b).length = BeyondDS.decNat nField+1 := by
  rw [nativeWire_exact]
  simp

private theorem nativeOracleRow_replay_length (M : Str → Str) (p : OracleContext)
    (index : Str) (out : ℕ) (g : FixedTopology.GateCode) (r : Row) :
    (nativeOracleRow M p index out g r).length ≤ BeyondDS.decNat p.1.1+1 := by
  unfold nativeOracleRow
  simp only [TwoKeyTree.rawXor,List.length_map,List.length_zip,nativeFullWire_exact,List.length_ofFn]
  exact Nat.min_le_left _ _

theorem nativeHybridRow_replay_length (M : Str → Str) (job : RenderContext)
    (i : ℕ) (g : FixedTopology.GateCode) (r : Row) :
    (nativeHybridRow M job i g r).length ≤ BeyondDS.decNat job.1.1.1+1 := by
  unfold nativeHybridRow
  dsimp only
  split
  · exact sliceWidth_le _ _ _ _
  · exact nativeOracleRow_replay_length _ _ _ _ _ _

theorem nativeHybridBits_replay_length (M : Str → Str) (job : RenderContext)
    (gs : List FixedTopology.GateCode) (outs : List ℕ) :
    (nativeHybridBits M job gs outs).length ≤
      job.1.1.2.2.2.2.length + 4*(BeyondDS.decNat job.1.1.1+1)*gs.length + outs.length := by
  have tableBound (i : ℕ) (g : FixedTopology.GateCode) :
      (nativeHybridTableWord M job i g).length ≤ 4*(BeyondDS.decNat job.1.1.1+1) := by
    unfold nativeHybridTableWord
    rw [List.flatMap_def]
    have h := flatten_map_bound (nativeHybridRow M job i g) rows
      (BeyondDS.decNat job.1.1.1+1) (nativeHybridRow_replay_length M job i g)
    simpa only [show rows.length=4 by rfl,Nat.mul_comm _ 4] using h
  unfold nativeHybridBits nativeHybridPayload
  simp only [List.length_append,List.length_map]
  exact Nat.add_le_add_right (Nat.add_le_add_left (flatten_mapIdx_bound _ _ _ tableBound) _) _

theorem requestInputWord_replay_length (q : ReplyRequest) :
    (requestInputWord q).length =
      2*((replayField q.1 0).length+(replayField q.1 3).length+(replayField q.1 2).length+
        q.2.2.2.length*(2*(BeyondDS.decNat (replayField q.1 0)+1)+2))+8 := by
  unfold requestInputWord
  rw [replayTuple_length]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  generalize h : q.2.2.2.length = k
  have hLabels : ∀ (indices : List ℕ), (BeyondDS.tup (indices.map
      (fun j => nativeWire (replayField q.1 0) (replayField q.1 7) j (q.2.2.2.getD j false)))).length =
      indices.length*(2*(BeyondDS.decNat (replayField q.1 0)+1)+2) := by
    intro indices
    rw [replayTuple_length,List.map_map]
    induction indices with
    | nil => simp
    | cons i indices ih =>
      simp only [List.map_cons,List.length_cons,List.sum_cons,Function.comp_def,nativeWire_replay_length] at ih ⊢
      rw [Nat.add_mul,ih]
      omega
  rw [hLabels,List.length_range]
  omega

theorem renderRequest_replay_length (M : Str → Str) (q : ReplyRequest) (challenge : Bool) :
    (renderRequest M q challenge).length ≤ (requestNonce q).length +
      4*(BeyondDS.decNat (replayField q.1 0)+1)*(requestPlan q).1.length + (requestPlan q).2.length := by
  unfold renderRequest
  exact nativeHybridBits_replay_length _ _ _ _

end PPSLattice.GarbRows

end FILE_GarbReplayFrameSizes

section FILE_GarbReplayFrameFits

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open ReactiveTape

private theorem replayField_mem_bound (cur w f : Str) (h : f ∈ BeyondDS.untupAux cur w) :
    f.length ≤ cur.length+w.length := by
  cases w with
  | nil => simp [BeyondDS.untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [BeyondDS.untupAux] at h
    | cons c rest =>
      rw [BeyondDS.untupAux] at h
      split at h
      · have hh := replayField_mem_bound (b::cur) rest f h
        simp only [List.length_cons] at hh ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hh := replayField_mem_bound [] rest f hm
            simp only [List.length_nil,List.length_cons] at hh ⊢
            omega
        · have hh := replayField_mem_bound cur rest f h
          simp only [List.length_cons] at hh ⊢
          omega
termination_by w.length

theorem replayField_length_bound (w : Str) (j : ℕ) : (replayField w j).length ≤ w.length := by
  unfold replayField
  by_cases h : j < (BeyondDS.untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil,Nat.zero_add] using
      replayField_mem_bound [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

theorem requestPlan_replay_bounds (q : ReplyRequest) (p : ℕ)
    (ha : circuitAdmissible q.2.2.2 = true) (hBody : q.2.2.2.length ≤ p)
    (hS : BeyondDS.decNat (replayField q.1 2) ≤ p)
    (hE : BeyondDS.decNat (replayField q.1 3) ≤ p)
    (hClock : p ≤ (replayField q.1 13).length) :
    (requestPlan q).1.length ≤ cellCap p/4 ∧ (requestPlan q).2.length ≤ p := by
  let C : RestrictedDec.Circuit := ⟨(nativeCircuit q.2.2.2).1,(nativeCircuit q.2.2.2).2⟩
  have hC : RestrictedDec.decCircuit q.2.2.2 = some C := by
    simp only [decCircuit_native,ha,if_true,C]
  have hOut := (decoded_circuit_outputs_le _ _ hC).trans hBody
  have hp : ((requestPlan q).1.map FixedTopology.interpret,(requestPlan q).2) =
      FixedTopology.compile (BeyondDS.decNat (replayField q.1 3))
        (BeyondDS.decNat (replayField q.1 2)) C := by
    unfold requestPlan
    exact FixedTopology.nativePlan_exact _ _ _ C (hE.trans hClock) (hS.trans hClock)
  constructor
  · have hL := congrArg (fun z : List FixedTopology.Gate × List ℕ => z.1.length) hp
    simp only [List.length_map] at hL
    have h := compile_cells_le _ _ p C hS hE hOut
    rw [hL]
    omega
  · exact (congrArg (fun z : List FixedTopology.Gate × List ℕ => z.2.length) hp).le.trans
      ((compiledOuts_length _ _ C).le.trans hOut)

def replayWorkClock (n p : ℕ) : ℕ := 64*(n+2)*(p+cellCap p/4+2)^3

def replayReplyBound (n p : ℕ) : ℕ := 16*(n+2)*(p+cellCap p/4+2)

private theorem rawRender_le_replayReplyBound (n p : ℕ) :
    n+4*(n+1)*(cellCap p/4)+p ≤ replayReplyBound n p := by
  unfold replayReplyBound
  let G := cellCap p/4
  change n+4*(n+1)*G+p ≤ 16*(n+2)*(p+G+2)
  nlinarith

private theorem rawInput_le_replayReplyBound (n p : ℕ) :
    2*(n+1+(p+1)+(p+1)+p*(2*(n+1)+2))+8 ≤ replayReplyBound n p := by
  unfold replayReplyBound
  let G := cellCap p/4
  change 2*(n+1+(p+1)+(p+1)+p*(2*(n+1)+2))+8 ≤ 16*(n+2)*(p+G+2)
  nlinarith

private theorem replyBound_le_replayWorkClock (n p : ℕ) :
    2*(3+(p+1)+p+p+replayReplyBound n p)+10 ≤ replayWorkClock n p := by
  unfold replayReplyBound replayWorkClock
  let G := cellCap p/4
  let b := p+G+2
  change 2*(3+(p+1)+p+p+16*(n+2)*b)+10 ≤ 64*(n+2)*b^3
  have hb : p+2 ≤ b := by dsimp [b]; omega
  have h1 : 1 ≤ b := by omega
  have hpow : b ≤ b^3 := by
    calc
      b = b*1*1 := by simp
      _ ≤ b*b*b := Nat.mul_le_mul (Nat.mul_le_mul_left b h1) h1
      _ = b^3 := by ring
  have ht := Nat.mul_le_mul_left (64*(n+2)) hpow
  have hp := Nat.mul_le_mul_left (n+2) (show p ≤ b by omega)
  nlinarith

structure ReplayPublicSizes (ctx : Str) (n p : ℕ) : Prop where
  security : replayField ctx 0 = encNat n
  budget : BeyondDS.decNat (replayField ctx 1) = p
  size : ∃ s ≤ p, replayField ctx 2 = encNat s
  width : ∃ ell ≤ p, replayField ctx 3 = encNat ell
  planClock : p ≤ (replayField ctx 13).length
  nonce : ∀ i, ((BeyondDS.untup (replayField ctx 6)).getD i []).length ≤ n

theorem ReplayPublicSizes.inputBound {ctx frame coins body : Str} {n p : ℕ}
    (h : ReplayPublicSizes ctx n p) (hBody : body.length ≤ p) :
    (requestInputWord (ctx,frame,coins,body)).length ≤ replayReplyBound n p := by
  obtain ⟨s,hs,hS⟩ := h.size
  obtain ⟨ell,he,hE⟩ := h.width
  rw [requestInputWord_replay_length]
  change 2*((replayField ctx 0).length+(replayField ctx 3).length+
    (replayField ctx 2).length+body.length*(2*(BeyondDS.decNat (replayField ctx 0)+1)+2))+8 ≤ _
  rw [h.security,hS,hE,BeyondDS.decNat_encNat_checked]
  simp only [encNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil,zero_add]
  have hh := Nat.mul_le_mul_right (2*(n+1)+2) hBody
  exact (show 2*(n+1+(ell+1)+(s+1)+body.length*(2*(n+1)+2))+8 ≤
    2*(n+1+(p+1)+(p+1)+p*(2*(n+1)+2))+8 by omega).trans (rawInput_le_replayReplyBound n p)

theorem ReplayPublicSizes.renderBound {ctx frame coins body : Str} {n p : ℕ}
    (h : ReplayPublicSizes ctx n p) (hBody : body.length ≤ p)
    (ha : circuitAdmissible body = true) (M : Str → Str) (challenge : Bool) :
    (renderRequest M (ctx,frame,coins,body) challenge).length ≤ replayReplyBound n p := by
  let q : ReplyRequest := (ctx,frame,coins,body)
  obtain ⟨s,hs,hS⟩ := h.size
  obtain ⟨ell,he,hE⟩ := h.width
  have hS' : BeyondDS.decNat (replayField q.1 2) ≤ p := by simpa [q,hS,BeyondDS.decNat_encNat_checked] using hs
  have hE' : BeyondDS.decNat (replayField q.1 3) ≤ p := by simpa [q,hE,BeyondDS.decNat_encNat_checked] using he
  obtain ⟨hG,hO⟩ := requestPlan_replay_bounds q p ha hBody hS' hE' h.planClock
  have hN : (requestNonce q).length ≤ n := h.nonce _
  have hn : BeyondDS.decNat (replayField q.1 0) = n := by
    simp [q,h.security,BeyondDS.decNat_encNat_checked]
  calc
    _ ≤ (requestNonce q).length + 4*(BeyondDS.decNat (replayField q.1 0)+1)*
        (requestPlan q).1.length + (requestPlan q).2.length := renderRequest_replay_length _ _ _
    _ ≤ n+4*(n+1)*(cellCap p/4)+p := by
      rw [hn]
      exact Nat.add_le_add (Nat.add_le_add hN (Nat.mul_le_mul_left _ hG)) hO
    _ ≤ _ := rawRender_le_replayReplyBound n p

/-- The only mutable wire data needed for the truncation bound. -/
structure ReplayFrameShape (p : ℕ) (frame : Str) : Prop where
  phase : (replayField frame 0).length ≤ 3
  cursor : ∃ j, replayField frame 1 = encNat j
  input : (replayField frame 2).length ≤ p

/-- Every nonterminal actual replay step fits and preserves the frame shape. -/
theorem localReplayStep_fits (machine M : Str → Str) {ctx frame coins : Str} {n p : ℕ}
    (h : ReplayPublicSizes ctx n p) (hFrame : ReplayFrameShape p frame)
    (hRunning : (localReplayStep machine (actualReplies M) (ctx,frame,coins)).1 = false) :
    let f := (localReplayStep machine (actualReplies M) (ctx,frame,coins)).2.2
    f.length ≤ replayWorkClock n p ∧ ReplayFrameShape p f := by
  let Good (out : ReactiveTape.Frame) :=
    out.1 = false → out.2.2.length ≤ replayWorkClock n p ∧ ReplayFrameShape p out.2.2
  suffices Good (localReplayStep machine (actualReplies M) (ctx,frame,coins)) from this hRunning
  let budget := BeyondDS.decNat (replayField ctx 1)
  let out := machine (BeyondDS.tup [replayField ctx 0,replayField frame 3,
      replayField frame 4,coins.take budget])
  let st := (replayField out 0).take budget
  let mv := (replayField out 1).take budget
  let body := replayField mv 1
  have hSt : st.length ≤ p := by
    exact (List.length_take_le _ _).trans h.budget.le
  have hBody : body.length ≤ p :=
    (replayField_length_bound _ _).trans ((List.length_take_le _ _).trans h.budget.le)
  have hEnd (hit bit : Bool) : Good (true,hit && bit,[]) := by
    intro hg
    contradiction
  have hNext (phase x reply : Str) (hPhase : phase.length ≤ 3) (hX : x.length ≤ p)
      (hReply : reply.length ≤ replayReplyBound n p)
      (hIndex : ¬ budget ≤ BeyondDS.decNat (replayField frame 1)) :
      Good (false,false,replayFrame phase (true::replayField frame 1) x st reply) := by
    intro _
    obtain ⟨i,hi⟩ := hFrame.cursor
    have hI : (true::replayField frame 1).length ≤ p+1 := by
      rw [hi,BeyondDS.decNat_encNat_checked,show budget=p from h.budget] at hIndex
      simp [hi,encNat]
      omega
    refine ⟨?_,?_⟩
    · rw [replayFrame_length]
      exact (show 2*(phase.length+(true::replayField frame 1).length+x.length+st.length+reply.length)+10 ≤
        2*(3+(p+1)+p+p+replayReplyBound n p)+10 by omega).trans (replyBound_le_replayWorkClock n p)
    · refine ⟨?_,?_,?_⟩
      · simpa only [replayField,replayFrame,BeyondDS.untup_tup_checked,List.getD_cons_zero] using hPhase
      · refine ⟨i+1,?_⟩
        simp only [replayField,replayFrame,BeyondDS.untup_tup_checked,List.getD_cons_succ,List.getD_cons_zero]
        change true::replayField frame 1 = encNat (i+1)
        rw [hi]
        rw [encNat,encNat,List.replicate_succ]
        rfl
      · simpa only [replayField,replayFrame,BeyondDS.untup_tup_checked,
          List.getD_cons_succ,List.getD_cons_zero] using hX
  unfold localReplayStep
  dsimp only
  split
  · exact hEnd _ _
  · rename_i hIndex
    split
    · split
      · rename_i hAux
        have ha : circuitAdmissible body = true := by
          change (circuitAdmissible body && _) = true at hAux
          simp only [Bool.and_eq_true] at hAux
          exact hAux.1
        exact hNext _ _ _ hFrame.phase hFrame.input (h.renderBound hBody ha M false) hIndex
      · exact hNext _ _ _ hFrame.phase hFrame.input (Nat.zero_le _) hIndex
    · split
      · split
        · split
          · exact hEnd _ _
          · exact hNext _ _ _ (by decide) hBody (h.inputBound hBody) hIndex
        · exact hEnd _ _
      · split
        · split
          · rename_i hGood
            have ha : circuitAdmissible body = true := by
              have hCircuit := hGood.2
              change (circuitAdmissible body && _) = true at hCircuit
              simp only [Bool.and_eq_true] at hCircuit
              exact hCircuit.1
            simp only [actualReplies]
            split
            · exact hNext _ _ _ (by decide) hFrame.input (h.renderBound hBody ha M true) hIndex
            · exact hEnd _ _
          · exact hEnd _ _
        · split <;> exact hEnd _ _

end PPSLattice.GarbRows

end FILE_GarbReplayFrameFits

section FILE_GarbReplayPreparedFits

set_option autoImplicit false
set_option maxHeartbeats 3500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF ReactiveTape

/-- The exact state constructed by the production replay before any activation. -/
def preparedReplayState (ctx : Str) (memo : Memo) : State :=
  let fs := BeyondDS.untup ctx
  ((BeyondDS.tup (fs.take 12 ++ [memoWord memo] ++ fs.drop 13),fs.getD 13 [],fs.getD 17 []),
    (false,false,fs.getD 15 []),fs.getD 16 [])

theorem straightReplay_preparedReplayState (machine M : Str → Str) (ctx : Str) (memo : Memo) :
    straightReplay machine M (ctx,memo) =
      ((replayField ctx 18).head?.getD false &&
        run (localReplayStep machine (actualReplies M)) (replayField ctx 14,preparedReplayState ctx memo)) := rfl

end PPSLattice.GarbRows

end FILE_GarbReplayPreparedFits

section FILE_GarbBatchAdversary

set_option autoImplicit false
set_option maxHeartbeats 1800000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.UniformPRF

def batchMessage (finish : Str × Memo → Bool) (ctx : Str) (qs : List Str) (log : Memo) :
    Str × Str :=
  match qs with
  | [] => ([],emitFinish (finish (ctx,log)))
  | q::qs => (batchPack ctx q qs log,emitQuery q)

@[simp] theorem batchContinue_message (finish : Str × Memo → Bool) (ctx : Str)
    (qs : List Str) (log : Memo) :
    batchContinue finish ctx qs log =
      BeyondDS.tup [(batchMessage finish ctx qs log).1,(batchMessage finish ctx qs log).2] := by
  cases qs <;> rfl

def CoinFrame (prepare : Str × Str → Str × List Str) (n : ℕ) {k : ℕ} (coins : Fin k → Bool) :
    BatchFrame :=
  let a := prepare (encNat n,List.ofFn coins)
  ⟨a.1,a.2⟩

noncomputable def prepareLaw (prepare : Str × Str → Str × List Str) (budget : Polynomial ℕ)
    (n : ℕ) : PMF BatchFrame :=
  (PMF.uniformOfFintype (Fin (budget.eval n) → Bool)).map (CoinFrame prepare n)

def withinBudget (k : ℕ) (msg : Str × Str) : Prop :=
  msg.1.length ≤ k ∧ msg.2.length ≤ k

theorem batchAdversary_initial (prepare : Str × Str → Str × List Str)
    (finish : Str × Memo → Bool) (budget : Polynomial ℕ) (n : ℕ)
    (h : ∀ f ∈ (prepareLaw prepare budget n).support,
      withinBudget (budget.eval n) (batchMessage finish f.context f.requests [])) :
    (batchAdversary prepare finish budget).activate n [] [] =
      (prepareLaw prepare budget n).map (fun frame => batchMessage finish frame.context frame.requests []) := by
  rw [RestrictedDec.Adversary.activate,prepareLaw,PMF.map_comp]
  apply GarbRows.map_congr_support
  intro coins hCoin
  have hs : CoinFrame prepare n coins ∈ (prepareLaw prepare budget n).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨coins,hCoin,rfl⟩
  have hMsg := h _ hs
  simp only [batchAdversary,batchStep_initial,batchContinue_message,BeyondDS.untup_tup_checked,
    List.getD_cons_zero,List.getD_cons_succ,Function.comp_def]
  change ((batchMessage finish (CoinFrame prepare n coins).context (CoinFrame prepare n coins).requests []).1.take
        (budget.eval n),
      (batchMessage finish (CoinFrame prepare n coins).context (CoinFrame prepare n coins).requests []).2.take
        (budget.eval n)) = batchMessage finish (CoinFrame prepare n coins).context (CoinFrame prepare n coins).requests []
  simp only [List.take_of_length_le hMsg.1,List.take_of_length_le hMsg.2,Prod.eta]

theorem batchAdversary_resume (prepare : Str × Str → Str × List Str)
    (finish : Str × Memo → Bool) (budget : Polynomial ℕ) (n : ℕ)
    (context q : Str) (qs : List Str) (log : Memo) (reply : Str)
    (h : withinBudget (budget.eval n) (batchMessage finish context qs ((q,reply)::log))) :
    (batchAdversary prepare finish budget).activate n (batchPack context q qs log) reply =
      PMF.pure (batchMessage finish context qs ((q,reply)::log)) := by
  unfold RestrictedDec.Adversary.activate
  simp only [batchAdversary,batchStep_resume,batchContinue_message,BeyondDS.untup_tup_checked,
    List.getD_cons_zero,List.getD_cons_succ,List.take_of_length_le h.1,List.take_of_length_le h.2,Prod.eta]
  exact PMF.map_const _ _

theorem batchAdversary_transitions (prepare : Str × Str → Str × List Str)
    (finish : Str × Memo → Bool) (budget : Polynomial ℕ) (n : ℕ) (good : FrameInvariant)
    (hFirst : ∀ f ∈ (prepareLaw prepare budget n).support,
      withinBudget (budget.eval n) (batchMessage finish f.context f.requests []))
    (hNext : ∀ ctx q qs log reply, good ctx q qs log → reply.length=n+1 →
      withinBudget (budget.eval n) (batchMessage finish ctx qs ((q,reply)::log)))
    (hGood : ∀ f ∈ (prepareLaw prepare budget n).support, ∀ q qs, f.requests=q::qs → good f.context q qs [])
    (hKeep : ∀ ctx q q' qs log reply, good ctx q (q'::qs) log → reply.length=n+1 →
      good ctx q' qs ((q,reply)::log)) :
    BatchTransitions (batchAdversary prepare finish budget) n (prepareLaw prepare budget n) batchPack
      (fun c l => finish (c,l)) good where
  initial := batchAdversary_initial prepare finish budget n hFirst
  initial_good := hGood
  resume := fun c q qs l w hg hw => batchAdversary_resume prepare finish budget n c q qs l w (hNext _ _ _ _ _ hg hw)
  preserve := hKeep

end PPSLattice.UniformPRF

end FILE_GarbBatchAdversary

section FILE_GarbBatchBounds

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity

namespace PPSLattice.UniformPRF

private theorem selfDelim_length (w : Str) : (BeyondDS.selfDelim w).length = 2*w.length+2 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [BeyondDS.selfDelim,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

private theorem tup_length_fields (fs : List Str) :
    (BeyondDS.tup fs).length = (fs.map (fun w : Str => 2*w.length+2)).sum := by
  induction fs with
  | nil => rfl
  | cons w fs ih =>
    change (BeyondDS.selfDelim w ++ BeyondDS.tup fs).length = _
    simp only [List.length_append,selfDelim_length,List.map_cons,List.sum_cons,ih]

private theorem tup_length_bound (fs : List Str) (k : ℕ) (h : ∀ w ∈ fs,w.length ≤ k) :
    (BeyondDS.tup fs).length ≤ fs.length*(2*k+2) := by
  rw [tup_length_fields]
  induction fs with
  | nil => simp
  | cons w fs ih =>
    have hW := h w (by simp)
    have hF := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [show (fs.length+1)*(2*k+2)=fs.length*(2*k+2)+(2*k+2) by ring]
    omega

private theorem memoWord_length_bound (m : Memo) (adr width : ℕ)
    (hAddress : ∀ item ∈ m,item.1.length ≤ adr)
    (hWidth : ∀ item ∈ m,item.2.length ≤ width) :
    (memoWord m).length ≤ m.length*(4*adr+4*width+10) := by
  unfold memoWord
  have hz : ∀ x ∈ m.map (fun kv => BeyondDS.tup [kv.1,kv.2]),
      x.length ≤ 2*adr+2*width+4 := by
    intro x hx
    obtain ⟨kv,hk,rfl⟩ := List.mem_map.mp hx
    rw [tup_length_fields]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have ha := hAddress kv hk
    have hw := hWidth kv hk
    omega
  simpa only [List.length_map,show 2*(2*adr+2*width+4)+2=4*adr+4*width+10 by omega] using
    tup_length_bound _ _ hz

def batchWordBound (context count adr width : ℕ) : ℕ :=
  2*context+2*adr+2*(count*(2*adr+2))+2*(count*(4*adr+4*width+10))+8

/-- A closed polynomial bound for the exact native collector state and its
output command. It suffices to preserve the count of pending plus read entries. -/
theorem batchMessage_within (finish : Str × Memo → Bool) (ctx : Str) (qs : List Str)
    (log : Memo) (context count adr width : ℕ)
    (hCtx : ctx.length ≤ context) (hCount : qs.length+log.length ≤ count)
    (hAddr : ∀ q ∈ qs,q.length ≤ adr) (hSeen : ∀ a ∈ log,a.1.length ≤ adr)
    (hReply : ∀ a ∈ log,a.2.length ≤ width) :
    withinBudget (batchWordBound context count adr width) (batchMessage finish ctx qs log) := by
  cases qs with
  | nil =>
    unfold withinBudget batchMessage
    simp only [List.length_nil,zero_le,true_and]
    change (emitFinish _).length ≤ _
    rw [emitFinish,tup_length_fields]
    simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,batchWordBound]
    omega
  | cons q qs =>
    have hQ := hAddr q (by simp)
    have hQs := tup_length_bound qs adr (fun a ha => hAddr a (List.mem_cons_of_mem _ ha))
    have hLog := memoWord_length_bound log adr width hSeen hReply
    have hqCount : qs.length ≤ count := by simp only [List.length_cons] at hCount; omega
    have hmCount : log.length ≤ count := by omega
    have hl₁ := hQs.trans (Nat.mul_le_mul_right (2*adr+2) hqCount)
    have hl₂ := hLog.trans (Nat.mul_le_mul_right (4*adr+4*width+10) hmCount)
    unfold withinBudget batchMessage
    constructor
    · change (batchPack ctx q qs log).length ≤ _
      rw [batchPack,tup_length_fields]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,batchWordBound]
      omega
    · change (emitQuery q).length ≤ _
      rw [emitQuery,tup_length_fields]
      simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,Nat.add_zero,batchWordBound]
      omega

end PPSLattice.UniformPRF

end FILE_GarbBatchBounds

section FILE_GarbReplayCoinBudget

set_option autoImplicit false
set_option maxHeartbeats 4500000
open QAlgorithms.Complexity Polynomial

namespace PPSLattice.GarbRows

open UniformPRF

/-- There is enough room for all eight independent fields in the work clock. -/
theorem replayTapeWidths_le_workClock (A : RestrictedDec.Adversary) (n : ℕ) :
    (replayTapeWidths A n).sum ≤ replayWorkClock n (A.p.eval n) := by
  let p := A.p.eval n
  let G := cellCap p/4
  let b := p+G+2
  have hp : p+1 ≤ b := by dsimp [b]; omega
  have hg : G ≤ b := by dsimp [b]; omega
  have h1 : 1 ≤ b := by omega
  have heq : cellCap p = 4*G := by simp [G,cellCap]
  have hSize (m : ℕ) : m.size ≤ m := (Nat.size_le).2 Nat.lt_two_pow_self
  have hc : cellBits A n ≤ 4*b := by
    change (cellCap p).size ≤ _
    rw [heq]
    exact (hSize _).trans (Nat.mul_le_mul_left _ hg)
  have hw : wireSideBits A n ≤ 2*b := by
    change (2*(p+G)).size ≤ _
    apply (hSize _).trans
    exact Nat.mul_le_mul_left _ (by dsimp [b]; omega)
  have hPB : p ≤ b := by omega
  have hNonce := Nat.mul_le_mul_left n hPB
  have hSetup := Nat.mul_le_mul_left (2*n+1) hPB
  have hKeys := Nat.mul_le_mul_left (2*n+1) hg
  have hRows := Nat.mul_le_mul_left (4*(n+1)) hg
  have hBlock : p+1+(2*n+1)*G ≤ (2*n+2)*b := by
    calc
      p+1+(2*n+1)*G ≤ b+(2*n+1)*b := Nat.add_le_add hp hKeys
      _ = _ := by ring
  have hLocal : (p+1)*(p+1+(2*n+1)*G) ≤ (2*n+2)*b^2 :=
    (Nat.mul_le_mul hp hBlock).trans_eq (by ring)
  have hb2 : b ≤ b^2 := by simpa [pow_two] using Nat.mul_le_mul_left b h1
  have hb3 : b^2 ≤ b^3 := by
    rw [show b^3=b^2*b by ring]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (b^2) h1
  have mulB (k : ℕ) : k*b ≤ k*b^2 := Nat.mul_le_mul_left _ hb2
  have hTotal : (replayTapeWidths A n).sum ≤ 16*(n+2)*b^2 := by
    simp only [replayTapeWidths,List.sum_cons,List.sum_nil,add_zero]
    change p+(cellBits A n+(wireSideBits A n+(n*p+((2*n+1)*p+
      ((2*n+1)*G+(4*(n+1)*G+(p+1)*(p+1+(2*n+1)*G))))))) ≤ _
    nlinarith [mulB 4,mulB 2,mulB n,mulB (2*n+1),mulB (4*(n+1))]
  apply hTotal.trans
  change 16*(n+2)*b^2 ≤ 64*(n+2)*b^3
  exact Nat.mul_le_mul (Nat.mul_le_mul_right (n+2) (by decide)) hb3

theorem replayTuple_length_bound (fs : List Str) (w : ℕ) (h : ∀ z ∈ fs, z.length ≤ w) :
    (BeyondDS.tup fs).length ≤ fs.length*(2*w+2) := by
  rw [replayTuple_length]
  induction fs with
  | nil => simp
  | cons z zs ih =>
    have hz := h z (by simp)
    have hzs := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem encNat_replay_length (n : ℕ) : (encNat n).length = n+1 := by simp [encNat]

private theorem nonceWords_collection_bound (nField r : Str) (p : ℕ) :
    (nonceWords nField p r).length ≤ p ∧
      ∀ w ∈ nonceWords nField p r, w.length ≤ BeyondDS.decNat nField := by
  constructor
  · simp [nonceWords,boundedRange]
  · intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact List.length_take_le _ _

private theorem padAddress_replay_length (nonce : Str) (i : ℕ) (row : Row) (port : Bool) :
    (padAddress nonce i row port).length = 2*(nonce.length+i)+14 := by
  change (BeyondDS.tup [nonce,encNat i,[row.1,row.2,port]]).length = _
  rw [replayTuple_length]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,encNat_replay_length,List.length_cons,List.length_nil]
  omega

private theorem batchRequests_collection_bound (clock : Str) (nonces : List Str) (G n p : ℕ)
    (hClock : G ≤ clock.length) (hNonce : nonces.length ≤ p)
    (hWidths : ∀ z ∈ nonces, z.length ≤ n) :
    (batchRequests clock nonces G).length ≤ 8*p*G ∧
      ∀ q ∈ batchRequests clock nonces G, q.length ≤ 2*(n+G)+14 := by
  constructor
  · rw [batchRequests_length _ _ _ hClock]
    exact (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right G hNonce)).trans_eq (by ring)
  · rw [batchRequests_exact _ _ _ hClock]
    intro q hq
    obtain ⟨⟨nonce,i,r,port⟩,hMem,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hn,hr⟩ := List.mem_product.mp hMem
    obtain ⟨hi,_⟩ := List.mem_product.mp hr
    have hN := hWidths _ hn
    have hI := List.mem_range.mp hi
    change (padAddress nonce i r port).length ≤ _
    rw [padAddress_replay_length]
    omega

theorem prepareReplay_collection_request_bounds (A : RestrictedDec.Adversary) (fresh : Bool)
    (n : ℕ) (r : Str) (hTape : replayWorkClock n (A.p.eval n) ≤ r.length) :
    let p := A.p.eval n
    let G := cellCap p/4
    let qs := (prepareReplay A fresh (encNat n,r)).2
    qs.length ≤ 8*p*G ∧ ∀ q ∈ qs, q.length ≤ 2*(n+G)+14 := by
  let p := A.p.eval n
  let G := cellCap p/4
  let b := p+G+2
  have hClock : (r.take (64*(n+2)*b*b*b)).length = replayWorkClock n p := by
    rw [List.length_take,show 64*(n+2)*b*b*b = replayWorkClock n p by unfold b G replayWorkClock; ring]
    exact Nat.min_eq_left hTape
  have hG : G ≤ replayWorkClock n p := by
    change G ≤ 64*(n+2)*b^3
    have h1 : 1 ≤ b := by dsimp [b]; omega
    have hB : G ≤ b := by dsimp [b]; omega
    have hb : b ≤ b^3 := by
      calc
        b = b*1*1 := by simp
        _ ≤ b*b*b := Nat.mul_le_mul (Nat.mul_le_mul_left b h1) h1
        _ = _ := by ring
    exact hB.trans (hb.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  unfold prepareReplay
  simp only [BeyondDS.decNat_encNat_checked]
  split
  · apply batchRequests_collection_bound
    · exact hG.trans_eq hClock.symm
    · exact (nonceWords_collection_bound _ _ _).1
    · simpa only [BeyondDS.decNat_encNat_checked] using (nonceWords_collection_bound (encNat n) _ p).2
  · simp

end PPSLattice.GarbRows

end FILE_GarbReplayCoinBudget

section FILE_GarbReplayCollection

set_option autoImplicit false
set_option maxHeartbeats 5500000
open Polynomial QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

def replayCollectionFieldCap (n p : ℕ) : ℕ :=
  replayWorkClock n p + n+p+4*(p+cellCap p/4)+8 + p*(2*n+2)+2*(n+p+3)+10

def replayCollectionContextCap (n p : ℕ) : ℕ := 38*replayCollectionFieldCap n p+38

private theorem encNat_collection_length (n : ℕ) : (encNat n).length = n+1 := by simp [encNat]

private theorem decBin_collection_length (w : Str) : decBin w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change Nat.bit b (decBin w) < 2^(w.length+1)
    exact Nat.bit_lt_two_pow_succ_iff.mpr ih

private theorem bitSlot_collection_bound (r : Str) (p G offset : ℕ) :
    decBin (tapeSlice r offset (2*(p+G)).size)/2 + 1 ≤ 4*(p+G)+3 := by
  let w := tapeSlice r offset (2*(p+G)).size
  have hLen : w.length ≤ (2*(p+G)).size := List.length_take_le _ _
  have h := (decBin_collection_length w).trans_le ((Nat.pow_le_pow_right (by decide) hLen).trans
    (HILLBridge.two_pow_size_le (2*(p+G))))
  change decBin w/2+1 ≤ 4*(p+G)+3
  omega

/-- All nineteen framed fields fit a fixed polynomial independently of the outer
collector's full fair coin budget or the actual values on that tape. -/
theorem prepareReplay_collection_context_bound (A : RestrictedDec.Adversary) (fresh : Bool)
    (n : ℕ) (r : Str) :
    (prepareReplay A fresh (encNat n,r)).1.length ≤ replayCollectionContextCap n (A.p.eval n) := by
  let p := A.p.eval n
  let G := cellCap p/4
  let ce := (cellCap p).size
  let we := (2*(p+G)).size
  let poolOffset := p+ce+we
  let setupOffset := poolOffset+n*p
  let keysOffset := setupOffset+(2*n+1)*p
  let rowOffset := keysOffset+(2*n+1)*G
  let localOffset := rowOffset+4*(n+1)*G
  let block := p+1+(2*n+1)*G
  let cap := replayCollectionFieldCap n p
  let b := p+G+2
  let sz := replayWorkClock n p
  let bucket := decBin (tapeSlice r (p+ce) we)/2
  let pool := nonceWords (encNat n) p (tapeSlice r poolOffset (n*p))
  let a := prepareAnnouncement A (encNat n,r)
  have hs := replayTapeWidths_le_workClock A n
  simp only [replayTapeWidths,cellBits,wireSideBits,List.sum_cons,List.sum_nil,add_zero] at hs
  change p+(ce+(we+(n*p+((2*n+1)*p+((2*n+1)*G+(4*(n+1)*G+(p+1)*block)))))) ≤ sz at hs
  have hANN := prepareAnnouncement_bounds A n r
  change a.1.length ≤ p ∧ a.2.1.length ≤ p+1 ∧ a.2.2.length ≤ p+1 at hANN
  obtain ⟨hState,hSize,hWidth⟩ := hANN
  have hPool : (BeyondDS.tup pool).length ≤ p*(2*n+2) := by
    have hPL : pool.length ≤ p := by simp [pool,nonceWords,boundedRange]
    apply (replayTuple_length_bound pool n ?_).trans (Nat.mul_le_mul_right _ hPL)
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    rw [BeyondDS.decNat_encNat_checked]
    exact List.length_take_le _ _
  have hFrame : (replayFrame (encNat 0) (encNat 0) [] a.1 (encNat n)).length ≤ 2*(n+p+3)+10 := by
    rw [replayFrame_length]
    simp only [encNat_collection_length,List.length_nil]
    omega
  have hGuess : bucket+1 ≤ 4*(p+G)+3 := bitSlot_collection_bound _ _ _ _
  have hClock : 64*(n+2)*b*b*b = sz := by unfold sz replayWorkClock b G; ring
  have hBlock : block ≤ (p+1)*block := Nat.le_mul_of_pos_left _ (by omega)
  have hTap (off width : ℕ) : (tapeSlice r off width).length ≤ width := List.length_take_le _ _
  unfold prepareReplay
  simp only [BeyondDS.decNat_encNat_checked]
  apply (replayTuple_length_bound _ cap ?_).trans
  · simp only [List.length_cons,List.length_nil]
    unfold replayCollectionContextCap
    change 19*(2*cap+2) ≤ 38*cap+38
    omega
  · intro z hz
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hh := encNat_collection_length n
      change (encNat n).length ≤ cap
      dsimp only [cap,replayCollectionFieldCap]
      omega
    · have hh : (boundedReplicate r p true).length ≤ p := by simp [boundedReplicate]
      simp only [List.length_append,List.length_cons,List.length_nil]
      change (boundedReplicate r p true).length+1 ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · change a.2.1.length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · change a.2.2.length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh : (boundedReplicate r bucket true).length ≤ bucket := by simp [boundedReplicate]
      simp only [List.length_append,List.length_cons,List.length_nil]
      change (boundedReplicate r bucket true).length+1 ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · simp only [List.length_cons,List.length_nil]
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · change (BeyondDS.tup pool).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := hTap setupOffset ((2*n+1)*p)
      change (tapeSlice r setupOffset ((2*n+1)*p)).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := hTap keysOffset ((2*n+1)*G)
      change (tapeSlice r keysOffset ((2*n+1)*G)).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := hTap rowOffset (4*(n+1)*G)
      change (tapeSlice r rowOffset (4*(n+1)*G)).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := hTap p ce
      change (tapeSlice r p ce).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · simp only [List.length_cons,List.length_nil]
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · exact Nat.zero_le _
    · have hh := List.length_take_le (64*(n+2)*b*b*b) r
      change (r.take (64*(n+2)*b*b*b)).length ≤ cap
      rw [hClock] at hh ⊢
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := List.length_take_le (p+1) r
      change (r.take (p+1)).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · change (replayFrame (encNat 0) (encNat 0) [] a.1 (encNat n)).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := hTap localOffset ((p+1)*block)
      change (tapeSlice r localOffset ((p+1)*block)).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := List.length_take_le block r
      change (r.take block).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · simp only [List.length_cons,List.length_nil]
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega

end PPSLattice.GarbRows

end FILE_GarbReplayCollection

section FILE_GarbReplayCollectorTransitions

set_option autoImplicit false
set_option maxHeartbeats 3600000
open Polynomial QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

def replayCollectionCount (p : ℕ) : ℕ := 8*p*(cellCap p/4)

def replayCollectionAddress (n p : ℕ) : ℕ := 2*(n+cellCap p/4)+14

def replayCollectionWordCap (n p : ℕ) : ℕ :=
  batchWordBound (replayCollectionContextCap n p) (replayCollectionCount p)
    (replayCollectionAddress n p) (n+1)

theorem replayCollectionBudget_eval (A : RestrictedDec.Adversary) (n : ℕ) :
    let p := A.p.eval n
    (replayCollectionBudget A).eval n =
      replayWorkClock n p+replayCollectionCount p+1+replayCollectionWordCap n p := by
  simp [replayCollectionBudget,replayCollectionWordCap,replayCollectionContextCap,
    replayCollectionFieldCap,replayCollectionCount,replayCollectionAddress,replayWorkClock,cellCap,batchWordBound]

theorem replayCollectionBudget_workClock (A : RestrictedDec.Adversary) (n : ℕ) :
    replayWorkClock n (A.p.eval n) ≤ (replayCollectionBudget A).eval n := by
  rw [replayCollectionBudget_eval]
  omega

theorem replayCollectionBudget_fuel (A : RestrictedDec.Adversary) (n : ℕ) :
    replayCollectionCount (A.p.eval n)+1 ≤ (replayCollectionBudget A).eval n := by
  rw [replayCollectionBudget_eval]
  omega

private theorem collectionWordCap_le_budget (A : RestrictedDec.Adversary) (n : ℕ) :
    replayCollectionWordCap n (A.p.eval n) ≤ (replayCollectionBudget A).eval n := by
  rw [replayCollectionBudget_eval]
  omega

structure ReplayCollectionInvariant (n p : ℕ) (ctx q : Str) (qs : List Str) (log : Memo) : Prop where
  ctxBound : ctx.length ≤ replayCollectionContextCap n p
  countBound : qs.length + log.length + 1 ≤ replayCollectionCount p
  queryBound : q.length ≤ replayCollectionAddress n p
  pendingBound : ∀ w ∈ qs, w.length ≤ replayCollectionAddress n p
  addressBound : ∀ w ∈ log, w.1.length ≤ replayCollectionAddress n p
  replyBound : ∀ w ∈ log, w.2.length ≤ n+1

private theorem prepareReplay_support_stats (A : RestrictedDec.Adversary) (fresh : Bool) (n : ℕ)
    (f : BatchFrame) (hf : f ∈ (prepareLaw (prepareReplay A fresh) (replayCollectionBudget A) n).support) :
    let p := A.p.eval n
    f.context.length ≤ replayCollectionContextCap n p ∧ f.requests.length ≤ replayCollectionCount p ∧
      ∀ q ∈ f.requests, q.length ≤ replayCollectionAddress n p := by
  rw [prepareLaw] at hf
  obtain ⟨coins,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hf
  have ht : replayWorkClock n (A.p.eval n) ≤ (List.ofFn coins).length := by
    simpa only [List.length_ofFn] using replayCollectionBudget_workClock A n
  exact ⟨prepareReplay_collection_context_bound A fresh n _,prepareReplay_collection_request_bounds A fresh n _ ht⟩

theorem prepareReplay_collection_fuel (A : RestrictedDec.Adversary) (fresh : Bool) (n : ℕ)
    (f : BatchFrame) (hf : f ∈ (prepareLaw (prepareReplay A fresh) (replayCollectionBudget A) n).support) :
    f.requests.length+1 ≤ (replayCollectionBudget A).eval n := by
  exact (Nat.succ_le_succ (prepareReplay_support_stats A fresh n f hf).2.1).trans
    (replayCollectionBudget_fuel A n)

private theorem collection_within (A : RestrictedDec.Adversary) (n : ℕ)
    (finish : Str × Memo → Bool) (ctx : Str) (qs : List Str) (log : Memo)
    (hCtx : ctx.length ≤ replayCollectionContextCap n (A.p.eval n))
    (hCount : qs.length+log.length ≤ replayCollectionCount (A.p.eval n))
    (hAddr : ∀ w ∈ qs, w.length ≤ replayCollectionAddress n (A.p.eval n))
    (hSeen : ∀ w ∈ log, w.1.length ≤ replayCollectionAddress n (A.p.eval n))
    (hReply : ∀ w ∈ log, w.2.length ≤ n+1) :
    withinBudget ((replayCollectionBudget A).eval n) (batchMessage finish ctx qs log) := by
  obtain ⟨h1,h2⟩ := batchMessage_within finish ctx qs log _ _ _ _ hCtx hCount hAddr hSeen hReply
  exact ⟨h1.trans (collectionWordCap_le_budget A n),h2.trans (collectionWordCap_le_budget A n)⟩

theorem prepareReplay_batchTransitions (A : RestrictedDec.Adversary) (fresh : Bool)
    (finish : Str × Memo → Bool) (n : ℕ) :
    BatchTransitions (batchAdversary (prepareReplay A fresh) finish (replayCollectionBudget A))
      n (prepareLaw (prepareReplay A fresh) (replayCollectionBudget A) n) batchPack
      (fun ctx m => finish (ctx,m)) (ReplayCollectionInvariant n (A.p.eval n)) := by
  let good := ReplayCollectionInvariant n (A.p.eval n)
  apply batchAdversary_transitions _ _ _ _ good
  · intro f hf
    obtain ⟨hc,hq,hw⟩ := prepareReplay_support_stats A fresh n f hf
    exact collection_within A n finish f.context f.requests [] hc (by simpa using hq) hw
      (by simp) (by simp)
  · intro ctx q qs log reply hGood hLen
    change ReplayCollectionInvariant n (A.p.eval n) ctx q qs log at hGood
    apply collection_within A n finish ctx qs ((q,reply)::log) hGood.ctxBound
    · simpa only [List.length_cons,add_assoc] using hGood.countBound
    · exact hGood.pendingBound
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hGood.queryBound
      · exact hGood.addressBound w hw
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hLen.le
      · exact hGood.replyBound w hw
  · intro f hf q qs hq
    obtain ⟨hc,hCount,hAddr⟩ := prepareReplay_support_stats A fresh n f hf
    rw [hq] at hCount hAddr
    refine ⟨hc,?_,hAddr q (by simp),fun w hw => hAddr w (List.mem_cons_of_mem _ hw),by simp,by simp⟩
    simpa using hCount
  · intro ctx q q' qs log reply hGood hLen
    change ReplayCollectionInvariant n (A.p.eval n) ctx q (q'::qs) log at hGood
    refine ⟨hGood.ctxBound,?_,hGood.pendingBound q' (by simp),
      fun w hw => hGood.pendingBound w (List.mem_cons_of_mem _ hw),?_,?_⟩
    · simpa only [List.length_cons,add_assoc,add_comm 1] using hGood.countBound
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hGood.queryBound
      · exact hGood.addressBound w hw
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hLen.le
      · exact hGood.replyBound w hw

/-- The uniform oracle experiment makes exactly the prepared finite batch
and then applies the supplied native finish procedure. -/
theorem prepareReplay_oracleRun (A : RestrictedDec.Adversary) (fresh : Bool)
    (finish : Str × Memo → Bool) (n : ℕ) (step : Memo → Str → PMF (Memo × Str))
    (hStep : SizedResponse n step) :
    oracleRun (batchAdversary (prepareReplay A fresh) finish (replayCollectionBudget A))
      n step ((replayCollectionBudget A).eval n+1) [] [] [] =
    (prepareLaw (prepareReplay A fresh) (replayCollectionBudget A) n).bind
      fun frame => (collectWithMemo step frame.requests [] []).map (fun memo => finish (frame.context,memo)) := by
  apply oracleRun_batch _ _ _ hStep _ _ _ _ (prepareReplay_batchTransitions A fresh finish n)
  intro frame hf
  exact (Nat.le_succ _).trans (prepareReplay_collection_fuel A fresh n frame hf)

theorem prepareReplay_batchLaw_uniformTape (A : RestrictedDec.Adversary) (fresh : Bool) (n : ℕ) :
    prepareLaw (prepareReplay A fresh) (replayCollectionBudget A) n =
      (AvgPHETH.uniformDist ((replayCollectionBudget A).eval n)).map fun r =>
        let b := prepareReplay A fresh (encNat n,r)
        (⟨b.1,b.2⟩ : BatchFrame) := by
  rw [prepareLaw,AvgPHETH.uniformDist,PMF.map_comp]
  rfl

theorem prepareReplay_realGame (F : PRFFamily) (A : RestrictedDec.Adversary) (fresh : Bool)
    (finish : Str × Memo → Bool) (n : ℕ) :
    realGame F (batchAdversary (prepareReplay A fresh) finish (replayCollectionBudget A)) n =
      (PMF.uniformOfFintype (Label n)).bind fun key =>
        (prepareLaw (prepareReplay A fresh) (replayCollectionBudget A) n).bind fun f =>
          (collect (fun _ q => PMF.pure (List.ofFn (F n key q))) f.requests []).map
            (fun m => finish (f.context,m)) := by
  unfold realGame
  congr 1
  funext key
  change oracleRun (batchAdversary (prepareReplay A fresh) finish (replayCollectionBudget A))
    n (fun seen q => PMF.pure (seen,List.ofFn (F n key q)))
    ((replayCollectionBudget A).eval n+1) [] [] [] = _
  rw [prepareReplay_oracleRun A fresh finish n _ (sizedResponse_real (F n) key)]
  simp only [collectWithMemo_real]

end PPSLattice.GarbRows

end FILE_GarbReplayCollectorTransitions

section FILE_GarbReplayClockCongruence

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice

theorem boundedReplicate_clock_congr {clock clock' : Str} (h : clock.length = clock'.length)
    (n : ℕ) (b : Bool) :
    boundedReplicate clock n b = boundedReplicate clock' n b := by
  simp only [boundedReplicate,List.map_const',List.length_take,h]

namespace FixedTopology

theorem nativePlan_clock_congr {clock clock' : Str} (h : clock.length = clock'.length)
    (ell s : ℕ) (gs : List (ℕ × ℕ)) (outs : List ℕ) :
    nativePlan clock ell s gs outs = nativePlan clock' ell s gs outs := by
  simp only [nativePlan,nativeSlots,boundedRange,h]

end FixedTopology

namespace GarbRows

open UniformPRF ReactiveTape

theorem nativeHybridBits_clock_congr (M : Str → Str) (ctx : OracleContext)
    (clear rows : Str) (cut : ℕ) {clock clock' : Str} (h : clock.length = clock'.length)
    (gates : List FixedTopology.GateCode) (outs : List ℕ) :
    nativeHybridBits M (ctx,clear,rows,cut,clock) gates outs =
      nativeHybridBits M (ctx,clear,rows,cut,clock') gates outs := by
  have hTable : nativeHybridTableWord M (ctx,clear,rows,cut,clock) =
      nativeHybridTableWord M (ctx,clear,rows,cut,clock') := by
    funext i g
    unfold nativeHybridTableWord
    congr 1
    funext r
    unfold nativeHybridRow
    dsimp only
    rw [boundedReplicate_clock_congr h]
  unfold nativeHybridBits nativeHybridPayload
  rw [hTable]

/-- Only the work clock value and unused context-tail fields may differ. -/
structure ReplayClockAgreement (left right : Str) : Prop where
  fields : ∀ i < 13, replayField left i = replayField right i
  clock : (replayField left 13).length = (replayField right 13).length

theorem ReplayClockAgreement.plan {left right : Str} (h : ReplayClockAgreement left right)
    (frame coins body : Str) :
    requestPlan (left,frame,coins,body) = requestPlan (right,frame,coins,body) := by
  unfold requestPlan
  rw [h.fields 3 (by decide),h.fields 2 (by decide)]
  exact FixedTopology.nativePlan_clock_congr h.clock _ _ _ _

theorem ReplayClockAgreement.base {left right : Str} (h : ReplayClockAgreement left right)
    (frame coins body : Str) (challenge : Bool) :
    requestBase (left,frame,coins,body) challenge = requestBase (right,frame,coins,body) challenge := by
  unfold requestBase requestNonce
  rw [h.fields 1 (by decide),h.fields 0 (by decide),h.fields 7 (by decide),
    h.fields 8 (by decide),h.fields 3 (by decide),h.fields 6 (by decide)]

theorem ReplayClockAgreement.oracle {left right : Str} (h : ReplayClockAgreement left right)
    (frame coins body : Str) (challenge : Bool) :
    requestOracle (left,frame,coins,body) challenge =
      requestOracle (right,frame,coins,body) challenge := by
  unfold requestOracle
  rw [h.base frame coins body challenge,h.fields 4 (by decide),h.fields 5 (by decide),
    h.plan frame coins body,h.fields 12 (by decide)]

theorem ReplayClockAgreement.clear {left right : Str} (h : ReplayClockAgreement left right)
    (frame coins body : Str) (challenge : Bool) :
    requestClear (left,frame,coins,body) challenge =
      requestClear (right,frame,coins,body) challenge := by
  unfold requestClear
  rw [h.plan frame coins body,h.fields 3 (by decide),boundedReplicate_clock_congr h.clock]

theorem ReplayClockAgreement.render {left right : Str} (h : ReplayClockAgreement left right)
    (M : Str → Str) (frame coins body : Str) (challenge : Bool) :
    renderRequest M (left,frame,coins,body) challenge =
      renderRequest M (right,frame,coins,body) challenge := by
  unfold renderRequest requestJob requestCut
  rw [h.plan frame coins body,h.oracle frame coins body challenge,h.clear frame coins body challenge,
    h.fields 9 (by decide),h.fields 10 (by decide),h.fields 11 (by decide)]
  exact nativeHybridBits_clock_congr M _ _ _ _ h.clock _ _

theorem ReplayClockAgreement.target {left right : Str} (h : ReplayClockAgreement left right)
    (frame coins body : Str) :
    checkTarget (left,frame,coins,body) = checkTarget (right,frame,coins,body) := by
  unfold checkTarget requestCut
  rw [h.plan frame coins body,h.base frame coins body true,h.clear frame coins body true,
    h.oracle frame coins body true,h.fields 10 (by decide)]

theorem replayStep_clock_congr (machine M : Str → Str) {left right : Str}
    (h : ReplayClockAgreement left right) (frame coins : Str) :
    localReplayStep machine (actualReplies M) (left,frame,coins) =
      localReplayStep machine (actualReplies M) (right,frame,coins) := by
  have hClass := classifyLocalReplay_congr_context machine left right frame coins
    (fun i hi => h.fields i (by omega))
  rw [← interpret_classifyLocalReplay,← interpret_classifyLocalReplay,← hClass]
  cases classifyLocalReplay machine left frame coins with
  | noReply result => rfl
  | input body resume =>
    apply congrArg resume
    change requestInputWord (left,frame,coins,body) = requestInputWord (right,frame,coins,body)
    unfold requestInputWord
    rw [h.fields 0 (by decide),h.fields 2 (by decide),h.fields 3 (by decide),h.fields 7 (by decide)]
  | aux body resume => exact congrArg resume (h.render M frame coins body false)
  | challenge body resume =>
    apply congrArg resume
    change (if checkTarget (left,frame,coins,body) then
      (true,renderRequest M (left,frame,coins,body) true) else (false,[])) = _
    rw [h.target frame coins body,h.render M frame coins body true]
    rfl

end GarbRows
end PPSLattice

end FILE_GarbReplayClockCongruence

section FILE_GarbReplayTapeNormalized

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 3400000

namespace PPSLattice.GarbRows

private def tapeClock (w : Str) : Str := List.replicate w.length false

/-- Erase the values of the three clock-only fields, preserving lengths and
leaving the other context fields and the oracle request list unchanged. -/
def normalizeReplayClocks (p : Str × List Str) : Str × List Str :=
  (BeyondDS.tup ((BeyondDS.untup p.1).mapIdx fun i w =>
    if i=13 ∨ i=14 ∨ i=17 then tapeClock w else w),p.2)

private theorem boundedUnary_fromLength (raw : Str) (k : ℕ) :
    boundedReplicate raw k true ++ [false] = encNat (min k raw.length) := by
  simp [boundedReplicate,List.map_const',encNat]

/-- Query preparation relies on the layout clock's length alone. -/
theorem batchRequests_congr_clock_length (clock other : Str) (nonces : List Str) (gates : ℕ)
    (h : clock.length = other.length) : batchRequests clock nonces gates = batchRequests other nonces gates := by
  unfold batchRequests
  simp only [boundedRange,boundedUnary_fromLength,h]

/-- The deterministic prelude on eight independent fields. All three replay
clocks are explicit functions of the public tape length. -/
def prepareReplayFromParts (A : RestrictedDec.Adversary) (fresh : Bool) (nField : Str)
    (total : ℕ) (fields : ReplayTapeParts) : Str × List Str :=
  let n := BeyondDS.decNat nField
  let p := A.p.eval n
  let G := cellCap p/4
  let b := p+G+2
  let clockLen := 64*(n+2)*b*b*b
  let block := p+1+(2*n+1)*G
  let clock := List.replicate (min clockLen total) false
  let fuel := List.replicate (min (p+1) total) false
  let blockClock := List.replicate (min block total) false
  let guess := decBin fields.slotGuess
  let side := decide (guess%2=1)
  let pool := nonceWords nField p fields.nonceTape
  let a := prepareAnnouncement A (nField,fields.announcement)
  let ready := decide (1 ≤ n) && decide (1 ≤ BeyondDS.decNat a.2.1) &&
    decide (1 ≤ BeyondDS.decNat a.2.2) && wireNodup pool
  let initial := replayFrame (encNat 0) (encNat 0) [] a.1 nField
  let context := BeyondDS.tup [nField,encNat (min p total),a.2.1,a.2.2,encNat (min (guess/2) total),
    [side],BeyondDS.tup pool,fields.setupTape,fields.keyTape,fields.rowTape,fields.cellGuess,[fresh],[],clock,
    fuel,initial,fields.localTape,blockClock,[ready]]
  (context,if ready then batchRequests clock pool G else [])

/-- Pointwise agreement with the original `prepareReplay` after erasing the
unused clock bits. This also keeps the original clipping behavior on short tapes. -/
theorem prepareReplay_normalized_exact (A : RestrictedDec.Adversary) (fresh : Bool) (nField raw : Str) :
    normalizeReplayClocks (prepareReplay A fresh (nField,raw)) =
      prepareReplayFromParts A fresh nField raw.length (splitReplayTape A (BeyondDS.decNat nField) raw) := by
  rw [splitReplayTape_offsets]
  unfold prepareReplay prepareReplayFromParts normalizeReplayClocks
  dsimp only
  simp only [cellBits,wireSideBits,tapeSlice,
    prepareAnnouncement_take_prefix,boundedUnary_fromLength,BeyondDS.untup_tup_checked,
    List.mapIdx_cons,List.mapIdx_nil,tapeClock,List.length_take]
  -- Only the separately returned request list still mentions the old work clock.
  congr 2
  apply batchRequests_congr_clock_length
  simp

private theorem prepare_map_congr_support {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  rw [PMF.map_apply,PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]

/-- Exact law of the normalized original prelude with a fair tape. The eight
records are independently sampled and no unused suffix bits enter the law. -/
theorem prepareReplay_normalized_law (A : RestrictedDec.Adversary) (fresh : Bool) (nField : Str)
    (total : ℕ) (h : (replayTapeWidths A (BeyondDS.decNat nField)).sum ≤ total) :
    (AvgPHETH.uniformDist total).map (fun raw => normalizeReplayClocks (prepareReplay A fresh (nField,raw))) =
      (replayTapeProduct A (BeyondDS.decNat nField)).map (prepareReplayFromParts A fresh nField total) := by
  rw [← splitReplayTape_law _ _ _ h,PMF.map_comp]
  apply prepare_map_congr_support
  intro raw hRaw
  rw [prepareReplay_normalized_exact,uniformDist_support_length total hRaw]
  rfl

end PPSLattice.GarbRows

end FILE_GarbReplayTapeNormalized

section FILE_GarbReplayClockRun

set_option autoImplicit false
set_option maxHeartbeats 2300000
open QAlgorithms.Complexity

namespace PPSLattice.ReactiveTape

/-- A unary fuel element is a tick whose bit is never read. The other
clocks specify only a response cap and a fixed coin consumption length. -/
theorem run_length_clocks (f : Step) (ctx ctx' clock clock' block block' fuel fuel' : Str)
    (frame : Frame) (coins : Str)
    (hRun : ∀ w r, f (ctx,w,r) = f (ctx',w,r))
    (hClock : clock.length = clock'.length) (hBlock : block.length = block'.length)
    (hFuel : fuel.length = fuel'.length) :
    run f (fuel,((ctx,clock,block),frame,coins)) =
      run f (fuel',((ctx',clock',block'),frame,coins)) := by
  induction fuel generalizing fuel' frame coins with
  | nil =>
    cases fuel' with
    | nil => rfl
    | cons b bs => simp at hFuel
  | cons b bs ih =>
    cases fuel' with
    | nil => simp at hFuel
    | cons b' bs' =>
      let next := if frame.1 then frame else f (ctx',frame.2.2,coins.take block'.length)
      have hL : step f (((ctx,clock,block),frame,coins),b) =
          ((ctx,clock,block),(next.1,next.2.1,next.2.2.take clock'.length),coins.drop block'.length) := by
        unfold step next
        simp only [hClock,hBlock,hRun]
      have hR : step f (((ctx',clock',block'),frame,coins),b') =
          ((ctx',clock',block'),(next.1,next.2.1,next.2.2.take clock'.length),coins.drop block'.length) :=
        rfl
      have hLen : bs.length = bs'.length := by simpa only [List.length_cons,Nat.succ.injEq] using hFuel
      change run f (bs,step f (((ctx,clock,block),frame,coins),b)) =
        run f (bs',step f (((ctx',clock',block'),frame,coins),b'))
      rw [hL,hR]
      exact ih _ _ _ hLen

end PPSLattice.ReactiveTape

namespace PPSLattice.GarbRows

open UniformPRF ReactiveTape

private def normFields (fs : List Str) : List Str :=
  fs.mapIdx fun i w => if i=13 ∨ i=14 ∨ i=17 then List.replicate w.length false else w

private theorem normFields_get (fs : List Str) (i : ℕ) :
    (normFields fs).getD i [] =
      if i=13 ∨ i=14 ∨ i=17 then List.replicate (fs.getD i []).length false else fs.getD i [] := by
  simp only [normFields,List.getD_eq_getElem?_getD,List.getElem?_mapIdx]
  cases fs[i]? <;> split <;> rfl

private theorem normFields_get_same (fs : List Str) (i : ℕ)
    (h₁₃ : i ≠ 13) (h₁₄ : i ≠ 14) (h₁₇ : i ≠ 17) :
    (normFields fs).getD i [] = fs.getD i [] := by
  simp only [normFields_get,h₁₃,h₁₄,h₁₇,or_self,if_false]

private theorem normFields_get_length (fs : List Str) (i : ℕ) :
    ((normFields fs).getD i []).length = (fs.getD i []).length := by
  rw [normFields_get]
  split
  · simp only [List.length_replicate]
  · rfl

private def insertReplayMemo (fs : List Str) (memo : Memo) : Str :=
  BeyondDS.tup (fs.take 12 ++ [memoWord memo] ++ fs.drop 13)

private theorem insertReplayMemo_before (fs : List Str) (memo : Memo) (i : ℕ)
    (hSize : 12 ≤ fs.length) (hi : i < 12) :
    replayField (insertReplayMemo fs memo) i = fs.getD i [] := by
  have hTake : (fs.take 12).length = 12 := by simp [List.length_take,Nat.min_eq_left hSize]
  simp only [insertReplayMemo,replayField,BeyondDS.untup_tup_checked,List.getD_eq_getElem?_getD]
  rw [List.append_assoc,List.getElem?_append_left (by rw [hTake]; exact hi),List.getElem?_take]
  simp only [hi,if_true]

private theorem insertReplayMemo_after (fs : List Str) (memo : Memo) (i : ℕ)
    (hSize : 12 ≤ fs.length) (hi : 13 ≤ i) :
    replayField (insertReplayMemo fs memo) i = fs.getD i [] := by
  have hTake : (fs.take 12 ++ [memoWord memo]).length = 13 := by
    simp [List.length_take,Nat.min_eq_left hSize]
  simp only [insertReplayMemo,replayField,BeyondDS.untup_tup_checked,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [hTake]; exact hi),hTake,List.getElem?_drop]
  rw [show 13+(i-13)=i by omega]

private theorem insertReplayMemo_own (fs : List Str) (memo : Memo) (hSize : 12 ≤ fs.length) :
    replayField (insertReplayMemo fs memo) 12 = memoWord memo := by
  have hTake : (fs.take 12).length = 12 := by simp [List.length_take,Nat.min_eq_left hSize]
  simp only [insertReplayMemo,replayField,BeyondDS.untup_tup_checked,List.getD_eq_getElem?_getD]
  rw [List.append_assoc,List.getElem?_append_right (by rw [hTake]),hTake]
  rfl

private theorem insertReplayMemo_clock_agree (fs : List Str) (memo : Memo)
    (hSize : 12 ≤ fs.length) :
    ReplayClockAgreement (insertReplayMemo fs memo) (insertReplayMemo (normFields fs) memo) := by
  have hNormLen : 12 ≤ (normFields fs).length := by simpa only [normFields,List.length_mapIdx] using hSize
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases hit : i = 12
    · subst i
      rw [insertReplayMemo_own fs memo hSize,insertReplayMemo_own (normFields fs) memo hNormLen]
    · have hBefore : i < 12 := by omega
      rw [insertReplayMemo_before fs memo i hSize hBefore,
        insertReplayMemo_before (normFields fs) memo i hNormLen hBefore,
        normFields_get_same fs i (by omega) (by omega) (by omega)]
  · rw [insertReplayMemo_after fs memo 13 hSize le_rfl,
      insertReplayMemo_after (normFields fs) memo 13 hNormLen le_rfl,normFields_get_length]

/-- The native replay ignores every clock bit discarded by normalization, even
on a short tape or a malformed prepared context. -/
theorem straightReplay_normalizeReplayClocks (machine M : Str → Str) (wire : Str)
    (requests : List Str) (memo : Memo) :
    straightReplay machine M ((normalizeReplayClocks (wire,requests)).1,memo) =
      straightReplay machine M (wire,memo) := by
  let fs := BeyondDS.untup wire
  let gs := normFields fs
  change straightReplay machine M (BeyondDS.tup gs,memo) = _
  unfold straightReplay
  simp only [BeyondDS.untup_tup_checked]
  change ((gs.getD 18 []).head?.getD false && run (localReplayStep machine (actualReplies M))
      (gs.getD 14 [],((insertReplayMemo gs memo,gs.getD 13 [],gs.getD 17 []),
        (false,false,gs.getD 15 []),gs.getD 16 []))) =
    ((fs.getD 18 []).head?.getD false && run (localReplayStep machine (actualReplies M))
      (fs.getD 14 [],((insertReplayMemo fs memo,fs.getD 13 [],fs.getD 17 []),
        (false,false,fs.getD 15 []),fs.getD 16 [])))
  have hNon (i : ℕ) (h₁₃ : i ≠ 13) (h₁₄ : i ≠ 14) (h₁₇ : i ≠ 17) :
      gs.getD i [] = fs.getD i [] := normFields_get_same fs i h₁₃ h₁₄ h₁₇
  rw [hNon 18 (by decide) (by decide) (by decide),
    hNon 15 (by decide) (by decide) (by decide),hNon 16 (by decide) (by decide) (by decide)]
  generalize hr : (fs.getD 18 []).head?.getD false = ready
  cases ready with
  | false => rfl
  | true =>
    have hSize : 12 ≤ fs.length := by
      by_contra hh
      have hOutside : ¬18 < fs.length := by omega
      rw [List.getD_eq_default fs [] (Nat.le_of_not_gt hOutside)] at hr
      contradiction
    change run (localReplayStep machine (actualReplies M)) _ =
      run (localReplayStep machine (actualReplies M)) _
    symm
    apply run_length_clocks
    · exact replayStep_clock_congr machine M (insertReplayMemo_clock_agree fs memo hSize)
    · exact (normFields_get_length fs 13).symm
    · exact (normFields_get_length fs 17).symm
    · exact (normFields_get_length fs 14).symm

end PPSLattice.GarbRows

end FILE_GarbReplayClockRun

section FILE_GarbIdealPrelude

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice.GarbRows

open UniformPRF

/-- Positive-width nonce words on a supported tape form one typed block per
activation. The ready test then gives injectivity of the whole reservoir. -/
theorem supportedNonceWords_indexed (n k : ℕ) (hn : 1 ≤ n) (raw : Str)
    (h : raw.length = n*k) :
    ∃ nonces : Fin k → Label n,
      nonceWords (encNat n) k raw = List.ofFn (fun i => List.ofFn (nonces i)) := by
  have hk : k ≤ raw.length := by rw [h]; exact Nat.le_mul_of_pos_left k hn
  let nword (j : ℕ) := (raw.drop (n*j)).take n
  let nonces (i : Fin k) := readLabel n (nword i.val)
  have hLength (i : ℕ) (hi : i < k) : (nword i).length = n := by
    have he : n*i+n ≤ n*k := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left n (Nat.succ_le_of_lt hi)
    simp only [nword,List.length_take,List.length_drop,h]
    omega
  have hword (i : Fin k) : List.ofFn (nonces i) = nword i.val := by
    symm
    apply List.ext_getElem
    · simp only [List.length_ofFn,hLength i.val i.isLt]
    · intro j hj _
      simp only [List.getElem_ofFn,nonces,readLabel,List.getD_eq_getElem _ _ hj]
  refine ⟨nonces,?_⟩
  rw [nonceWords_of_length _ _ _ hk]
  apply List.ext_getElem
  · simp
  · intro j hj _
    have hjk : j < k := by simpa only [List.length_map,List.length_range] using hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,hword (⟨j,hjk⟩ : Fin k)]
    rfl

end PPSLattice.GarbRows

end FILE_GarbIdealPrelude

section FILE_GarbIdealPreludeBatch

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.GarbRows

open UniformPRF

def preparedPartsReady (A : RestrictedDec.Adversary) (n : ℕ) (parts : ReplayTapeParts) : Bool :=
  let ann := prepareAnnouncement A (encNat n,parts.announcement)
  decide (1 ≤ n) && decide (1 ≤ BeyondDS.decNat ann.2.1) &&
    decide (1 ≤ BeyondDS.decNat ann.2.2) && wireNodup (nonceWords (encNat n) (A.p.eval n) parts.nonceTape)

theorem preparedParts_ready_read (A : RestrictedDec.Adversary) (fresh : Bool)
    (n total : ℕ) (parts : ReplayTapeParts) :
    (replayField (prepareReplayFromParts A fresh (encNat n) total parts).1 18).head?.getD false =
      preparedPartsReady A n parts := by
  simp only [prepareReplayFromParts,preparedPartsReady,BeyondDS.decNat_encNat_checked,
    replayField,BeyondDS.untup_tup_checked,List.getD_cons_succ,List.getD_cons_zero,List.head?_cons,Option.getD_some]

theorem preparedParts_requests_at_ready (A : RestrictedDec.Adversary) (fresh : Bool)
    (n total : ℕ) (parts : ReplayTapeParts) (h : preparedPartsReady A n parts = true) :
    let k := A.p.eval n
    let clock := List.replicate (min (replayWorkClock n k) total) false
    (prepareReplayFromParts A fresh (encNat n) total parts).2 =
      batchRequests clock (nonceWords (encNat n) k parts.nonceTape) (cellCap k/4) := by
  unfold prepareReplayFromParts
  simp only [BeyondDS.decNat_encNat_checked]
  change (if preparedPartsReady A n parts then batchRequests _ _ _ else []) = _
  have ht (k : ℕ) : 64*(n+2)*(k+cellCap k/4+2)*(k+cellCap k/4+2)*(k+cellCap k/4+2) =
      replayWorkClock n k := by unfold replayWorkClock; ring
  rw [h,if_pos rfl,ht]

end PPSLattice.GarbRows

end FILE_GarbIdealPreludeBatch

section FILE_GarbMarkedGame

set_option autoImplicit false
set_option maxHeartbeats 8000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem beforeChallenge_support (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (tape : List (Label n)) (ph : ℕ) (x st input : Str)
    (hx : ph=1 → x.length=ell) (q : ChallengeStop n)
    (h : Sum.inr q ∈ (beforeChallenge F A n s ell raw tape ph x st input).support) :
    q.input.length=ell ∧ circSize q.circuit ≤ s ∧ q.circuit.outs.length ≤ A.p.eval n := by
  have hb := fallbackBefore_not_request q
  induction tape generalizing ph x st input with
  | nil => exact (hb h).elim
  | cons nonce tape ih =>
    rw [beforeChallenge] at h
    obtain ⟨r,hr,hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    cases hm' : decGMove r.2 with
    | query C =>
      cases C with
      | none => exact ih _ _ _ _ hx (by simpa only [hm'] using hm)
      | some C =>
        by_cases hC : circSize C ≤ s
        · simp only [hm',if_pos hC] at hm
          obtain ⟨w,_,hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
          exact ih _ _ _ _ hx hw
        · exact ih _ _ _ _ hx (by simpa only [hm',if_neg hC] using hm)
    | input x' =>
      by_cases hk : ph=0 ∧ x'.length=ell
      · exact ih _ _ _ _ (fun _ => hk.2) (by simpa only [hm',if_pos hk] using hm)
      · exact (hb (by simpa only [hm',if_neg hk] using hm)).elim
    | circ C =>
      cases C with
      | none => exact (hb (by simpa only [hm'] using hm)).elim
      | some C =>
        by_cases hC : ph=1 ∧ circSize C ≤ s
        · simp only [hm',if_pos hC,PMF.support_pure,Set.mem_singleton_iff] at hm
          obtain rfl := Sum.inr.inj hm
          exact ⟨hx hC.1,hC.2,(challenge_outputs_le _ _ hm').trans
            (activate_move_bound A n st input r hr).2⟩
        · exact (hb (by simpa only [hm',if_neg hC] using hm)).elim
    | guess b =>
      by_cases hp : ph=2
      · simp [hm',hp] at hm
      · exact (hb (by simpa only [hm',if_neg hp] using hm)).elim

end PPSLattice.GarbRows

end FILE_GarbMarkedGame

section FILE_GarbNativeSemanticStep

set_option autoImplicit false
set_option maxHeartbeats 3500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def numFrame (ph i : ℕ) (x st ct : Str) : Str :=
  replayFrame (encNat ph) (encNat i) x st ct

@[simp] theorem numFrame_phase (ph i : ℕ) (x st ct : Str) :
    replayField (numFrame ph i x st ct) 0=encNat ph := by
  simp [numFrame,replayFrame,replayField,BeyondDS.untup_tup_checked]

@[simp] theorem numFrame_index (ph i : ℕ) (x st ct : Str) :
    replayField (numFrame ph i x st ct) 1=encNat i := by
  simp [numFrame,replayFrame,replayField,BeyondDS.untup_tup_checked]

@[simp] theorem numFrame_input (ph i : ℕ) (x st ct : Str) :
    replayField (numFrame ph i x st ct) 2=x := by
  simp [numFrame,replayFrame,replayField,BeyondDS.untup_tup_checked]

@[simp] theorem numFrame_state (ph i : ℕ) (x st ct : Str) :
    replayField (numFrame ph i x st ct) 3=st := by
  simp [numFrame,replayFrame,replayField,BeyondDS.untup_tup_checked]

@[simp] theorem numFrame_reply (ph i : ℕ) (x st ct : Str) :
    replayField (numFrame ph i x st ct) 4=ct := by
  simp [numFrame,replayFrame,replayField,BeyondDS.untup_tup_checked]

@[reducible] def runtimeRoundOutput (machine : Str → Str) (nField st reply : Str) (p : ℕ) (coins : Str) :
    Str × Str :=
  let out := machine (BeyondDS.tup [nField,st,reply,coins.take p])
  ((replayField out 0).take p,(replayField out 1).take p)

def localNext (ph i : ℕ) (x st ct : Str) : ReactiveTape.Frame :=
  (false,false,numFrame ph (i+1) x st ct)

def localTerminal (hit bit : Bool) : ReactiveTape.Frame :=
  (true,hit && bit,[])

private theorem ensucc (i : ℕ) : true::encNat i=encNat (i+1) := rfl

/-- Connect the exact bounded native controller to the source transition,
retaining the actual body word seen by each reply policy. -/
theorem localReplayStep_semantic (machine : Str → Str) (R : ReplayReplies) (ctx : Str)
    (n p s ell w : ℕ) (side : Bool) (ph i : ℕ) (x st ct coins : Str)
    (hn : replayField ctx 0=encNat n) (hp : replayField ctx 1=encNat p)
    (hs : replayField ctx 2=encNat s) (he : replayField ctx 3=encNat ell)
    (hw : replayField ctx 4=encNat w) (hb : replayField ctx 5=[side]) :
    let frame := numFrame ph i x st ct
    let out := runtimeRoundOutput machine (encNat n) st ct p coins
    let body := replayField out.2 1
    let call : ReplyRequest := (ctx,frame,coins,body)
    let hit := decide (ph=2)
    let fallback := (coins.drop p).head?.getD false
    localReplayStep machine R (ctx,frame,coins) =
      if p ≤ i then localTerminal hit fallback else
      match decGMove out.2 with
      | .query (some C) =>
        localNext ph i x out.1 (if circSize C ≤ s then R.aux call else [])
      | .query none => localNext ph i x out.1 []
      | .input y =>
        if ph=0 ∧ y.length=ell then
          if w < ell ∧ y.getD w false=side then localTerminal false false
          else localNext 1 i y out.1 (R.input call)
        else localTerminal hit fallback
      | .circ (some C) =>
        if ph=1 ∧ circSize C ≤ s then
          let reply := R.challenge call
          if reply.1 then localNext 2 i x out.1 reply.2 else localTerminal false false
        else localTerminal hit fallback
      | .circ none => localTerminal hit fallback
      | .guess b => localTerminal hit b := by
  simp only [← interpret_classifyLocalReplay,classifyLocalReplay,classifyReplayFields,
    hn,hp,hs,he,hw,hb,numFrame_phase,numFrame_index,numFrame_input,numFrame_state,numFrame_reply,
    BeyondDS.decNat_encNat_checked,List.head?_cons,Option.getD_some]
  have hd (v : Str) : decGMove v = semanticNativeMove (replayField v 0) (replayField v 1) :=
    decGMove_native v
  simp only [hd,semanticNativeMove]
  set raw := machine (BeyondDS.tup [encNat n,st,ct,List.take p coins])
  by_cases hBudget : p ≤ i
  · rw [if_pos hBudget,if_pos hBudget]
    rfl
  · simp only [hBudget,if_false]
    set tag := moveTag (replayField (List.take p (replayField raw 1)) 0)
    set body := replayField (List.take p (replayField raw 1)) 1
    simp only [actionCircuitOK_encNat,actionNext_eq_frame,actionFinish_eq_frame,circSize]

    have hHead : body.head?.getD false=body.headD false := by cases body <;> rfl
    cases ht : tag with
    | zero =>
      by_cases hAdm : circuitAdmissible body = true
      · simp only [hAdm,if_true,LocalReplayAction.interpret]
        by_cases hC : (nativeCircuit body).1.length ≤ s
        · simp [hC,localNext,numFrame,actionNext_eq_frame,ensucc]
        · simp [hC,localNext,numFrame,ensucc]
      · have hA : circuitAdmissible body=false := Bool.eq_false_iff.mpr hAdm
        simp [hA,LocalReplayAction.interpret,localNext,numFrame,ensucc]
    | succ tag =>
      cases tag with
      | zero =>
        by_cases hI : ph=0 ∧ body.length=ell
        · by_cases hX : w<ell ∧ body.getD w false=side
          · simp only [hI,hX,if_true,LocalReplayAction.interpret,localTerminal]
            rfl
          · simp only [hI,hX,if_true,if_false,LocalReplayAction.interpret,localNext,numFrame,ensucc]
            rfl
        · simp only [hI,if_false,LocalReplayAction.interpret,localTerminal]
          rfl
      | succ tag =>
        cases tag with
        | zero =>
          by_cases hAdm : circuitAdmissible body = true
          · by_cases hC : ph=1 ∧ (nativeCircuit body).1.length ≤ s
            · have hPhase := hC.1
              have hBound := hC.2
              simp [hAdm,hPhase,hBound,LocalReplayAction.interpret,localNext,numFrame,ensucc,localTerminal]
            · simp [hAdm,hC,LocalReplayAction.interpret,localTerminal]
          · have hA : circuitAdmissible body=false := Bool.eq_false_iff.mpr hAdm
            simp [hA,LocalReplayAction.interpret,localTerminal]
        | succ tag =>
          by_cases hPhase : ph=2
          · simp only [hPhase,if_true,LocalReplayAction.interpret,hHead,decide_true,localTerminal]
            rfl
          · simp only [hPhase,if_false,LocalReplayAction.interpret,decide_false,localTerminal]
            rfl

end PPSLattice.GarbRows

end FILE_GarbNativeSemanticStep

section FILE_GarbNativeRealContext

set_option autoImplicit false
set_option maxHeartbeats 14000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

structure RealReplayContext (F : PRFFamily) (ctx : Str) (n p s ell : ℕ)
    (raw keys rows : Str) (slot : ℕ × Bool) (cut : ℕ) (fresh : Bool)
    (pool : List (Label n)) (key : Label n) : Prop where
  security : replayField ctx 0=encNat n
  budget : replayField ctx 1=encNat p
  size : replayField ctx 2=encNat s
  width : replayField ctx 3=encNat ell
  wire : replayField ctx 4=encNat slot.1
  side : replayField ctx 5=[slot.2]
  nonces : replayField ctx 6=BeyondDS.tup (pool.map List.ofFn)
  setup : replayField ctx 7=raw
  internal : replayField ctx 8=keys
  replacement : replayField ctx 9=rows
  cell : decBin (replayField ctx 10)=cut
  switch : replayField ctx 11=[fresh]
  memo : ∀ nonce ∈ pool, ∀ g < cellCap p/4, ∀ r port,
    readLabel (n+1) (replayLookup (padAddress (List.ofFn nonce) g r port)
      (decodeMemo (replayField ctx 12)))=F n key (padAddress (List.ofFn nonce) g r port)
  clock : replayWorkClock n p ≤ (replayField ctx 13).length
  size_le : s ≤ p
  width_le : ell ≤ p
  width_pos : 0<ell

theorem requestNonce_nth {n : ℕ} (ctx : Str) (pool : List (Label n))
    (hPool : replayField ctx 6=BeyondDS.tup (pool.map List.ofFn))
    (ph i : ℕ) (x st ct coins body : Str) (nonce : Label n) (hNonce : pool[i]?=some nonce) :
    requestNonce (ctx,numFrame ph i x st ct,coins,body)=List.ofFn nonce := by
  simp only [requestNonce,hPool,BeyondDS.untup_tup_checked,numFrame_index,
    BeyondDS.decNat_encNat_checked,List.getD_eq_getElem?_getD,List.getElem?_map,hNonce,Option.map_some,Option.getD_some]

theorem realReplay_clock_counts {F : PRFFamily} {ctx : Str} {n p s ell : ℕ}
    {raw keys rows : Str} {slot : ℕ × Bool} {cut : ℕ} {fresh : Bool}
    {pool : List (Label n)} {key : Label n}
    (h : RealReplayContext F ctx n p s ell raw keys rows slot cut fresh pool key) :
    ell ≤ (replayField ctx 13).length ∧ s ≤ (replayField ctx 13).length ∧
      cellCap p/4 ≤ (replayField ctx 13).length := by
  have hw : p+cellCap p/4+2 ≤ replayWorkClock n p := by
    unfold replayWorkClock
    let b := p+cellCap p/4+2
    have hb : b ≤ b^3 := Nat.le_self_pow (by decide : 3 ≠ 0) b
    have h64 : 0 < 64*(n+2) := by positivity
    exact hb.trans (Nat.le_mul_of_pos_left _ h64)
  exact ⟨h.width_le.trans ((by omega : p ≤ p+cellCap p/4+2).trans (hw.trans h.clock)),
    h.size_le.trans ((by omega : p ≤ p+cellCap p/4+2).trans (hw.trans h.clock)),
    (by omega : cellCap p/4 ≤ p+cellCap p/4+2).trans (hw.trans h.clock)⟩

theorem realReplayContext_public {F : PRFFamily} {ctx : Str} {n p s ell : ℕ}
    {raw keys rows : Str} {slot : ℕ × Bool} {cut : ℕ} {fresh : Bool}
    {pool : List (Label n)} {key : Label n}
    (h : RealReplayContext F ctx n p s ell raw keys rows slot cut fresh pool key) :
    ReplayPublicSizes ctx n p := by
  refine ⟨h.security,?_,⟨s,h.size_le,h.size⟩,⟨ell,h.width_le,h.width⟩,?_,?_⟩
  · simp only [h.budget,BeyondDS.decNat_encNat_checked]
  · apply le_trans _ h.clock
    unfold replayWorkClock
    let b := p+cellCap p/4+2
    have hb : b ≤ b^3 := Nat.le_self_pow (by decide : 3 ≠ 0) b
    exact (show p ≤ b by dsimp only [b]; omega).trans
      (hb.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · intro i
    simp only [h.nonces,BeyondDS.untup_tup_checked,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases hm : pool[i]? <;> simp

end PPSLattice.GarbRows

end FILE_GarbNativeRealContext

section FILE_GarbRealPrelude

set_option autoImplicit false
set_option maxHeartbeats 2600000
open Polynomial QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

/-- Collect the responses at the exact prepared request addresses in the
reverse order in which the native collector stores them. -/
def replayRealMemo {n : ℕ} (F : PRFFunction n) (key : Label n) (qs : List Str) : Memo :=
  (qs.map fun q => (q,List.ofFn (F key q))).reverse

def normalizedRealObserver (A : RestrictedDec.Adversary) (F : PRFFamily)
    (fresh : Bool) (n total : ℕ) (key : Label n) (parts : ReplayTapeParts) : Bool :=
  let f := prepareReplayFromParts A fresh (encNat n) total parts
  straightReplay A.f (prfWord F) (f.1,replayRealMemo (F n) key f.2)

/-- Exact outer real game as an independent uniform key followed by eight
independent tape fields for the normalized observer. -/
theorem realGame_for_normalized_parts (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n : ℕ) :
    realGame F (batchAdversary (prepareReplay A fresh) (straightReplay A.f (prfWord F))
      (replayCollectionBudget A)) n =
    (PMF.uniformOfFintype (Label n)).bind fun key =>
      (replayTapeProduct A n).map (normalizedRealObserver A F fresh n ((replayCollectionBudget A).eval n) key) := by
  let total := (replayCollectionBudget A).eval n
  have ht : (replayTapeWidths A n).sum ≤ total :=
    (replayTapeWidths_le_workClock A n).trans (replayCollectionBudget_workClock A n)
  rw [prepareReplay_realGame,prepareReplay_batchLaw_uniformTape]
  congr 1
  funext key
  let observer (fr : Str × List Str) :=
    straightReplay A.f (prfWord F) (fr.1,replayRealMemo (F n) key fr.2)
  have hNorm (fr : Str × List Str) : observer fr = observer (normalizeReplayClocks fr) := by
    exact (straightReplay_normalizeReplayClocks A.f (prfWord F) fr.1 fr.2
      (replayRealMemo (F n) key fr.2)).symm
  simp only [collect_real,List.append_nil,PMF.pure_map]
  rw [PMF.bind_map]
  change (AvgPHETH.uniformDist total).bind
    (fun raw => PMF.pure (observer (prepareReplay A fresh (encNat n,raw)))) = _
  change (AvgPHETH.uniformDist total).map
    (fun raw => observer (prepareReplay A fresh (encNat n,raw))) = _
  simp_rw [hNorm (prepareReplay A fresh (encNat n,_))]
  change ((AvgPHETH.uniformDist total).map
      (observer ∘ (fun raw => normalizeReplayClocks (prepareReplay A fresh (encNat n,raw))))) = _
  rw [← PMF.map_comp]
  have hPrep := prepareReplay_normalized_law A fresh (encNat n) total
    (by simpa only [BeyondDS.decNat_encNat_checked] using ht)
  rw [BeyondDS.decNat_encNat_checked] at hPrep
  rw [hPrep,PMF.map_comp]
  rfl

end PPSLattice.GarbRows

end FILE_GarbRealPrelude

section FILE_GarbSeedInjection

set_option autoImplicit false
set_option maxHeartbeats 2300000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def seedOffset (n j : ℕ) (side : Bool) : ℕ := (2*n+1)*j + if side then n else 0

/-- The cut game can take one guessed seed from the oracle's key directly.
Every other bit of the original tape is still independent and fair. -/
theorem fairTape_split_seed (n count j : ℕ) (side : Bool) (hj : j < count) :
    (PMF.uniformOfFintype (Label n)).bind (fun seed =>
      (AvgPHETH.uniformDist (seedOffset n j side)).bind fun before =>
        (AvgPHETH.uniformDist ((2*n+1)*count - (seedOffset n j side+n))).map
          fun after => before ++ List.ofFn seed ++ after) =
      AvgPHETH.uniformDist ((2*n+1)*count) := by
  let off := seedOffset n j side
  let tail := (2*n+1)*count-(off+n)
  have hs : (2*n+1)*(j+1) ≤ (2*n+1)*count := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at hs
  have h : off+n ≤ (2*n+1)*count := by
    cases side <;> simp [off,seedOffset] <;> omega
  have hlen : off+(n+tail)=(2*n+1)*count := by dsimp [tail]; omega
  change (PMF.uniformOfFintype (Label n)).bind (fun seed =>
    (AvgPHETH.uniformDist off).bind fun before =>
      (AvgPHETH.uniformDist tail).map fun after => before ++ List.ofFn seed ++ after) = _
  rw [PMF.bind_comm]
  have hs' (before : Str) :
      ((PMF.uniformOfFintype (Label n)).bind fun seed =>
        (AvgPHETH.uniformDist tail).map fun after => before ++ List.ofFn seed ++ after) =
      (AvgPHETH.uniformDist (n+tail)).map (before ++ ·) := by
    rw [← uniformDist_bind_append n tail,PMF.map_bind]
    unfold AvgPHETH.uniformDist at *
    simp only [PMF.bind_map,PMF.map_comp,Function.comp_def,List.append_assoc]
  simp_rw [hs']
  rw [uniformDist_bind_append, hlen]

private theorem installed_bit_off {n off : ℕ} (before after : Str) (h : before.length=off)
    (a b : Label n) (i : ℕ) (hi : i < off ∨ off+n ≤ i) :
    (before ++ List.ofFn a ++ after).getD i false =
      (before ++ List.ofFn b ++ after).getD i false := by
  rcases hi with hi | hi
  · rw [List.append_assoc,List.append_assoc,List.getD_append _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by simpa [h] using hi),
      List.getD_append_right _ _ _ _ (by simpa [h] using hi)]
    simp [h]

private theorem installed_bit_on {n off : ℕ} (before after : Str) (h : before.length=off)
    (a : Label n) (i : Fin n) :
    (before ++ List.ofFn a ++ after).getD (off+i.val) false = a i := by
  rw [List.getD_append _ _ _ _ (by simpa [h] using Nat.add_lt_add_left i.isLt off)]
  rw [List.getD_append_right _ _ _ _ (by omega),h,Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn]

private theorem key_cell_range (n j w : ℕ) (side b : Bool) (i : Fin n)
    (hh : w ≠ j ∨ b ≠ side) :
    seedOffset n w b+i.val < seedOffset n j side ∨
      seedOffset n j side+n ≤ seedOffset n w b+i.val := by
  have ha := i.isLt
  rcases lt_trichotomy w j with hw | rfl | hw
  · have hb : (2*n+1)*(w+1) ≤ (2*n+1)*j := Nat.mul_le_mul_left _ hw
    rw [Nat.mul_succ] at hb
    left
    cases b <;> cases side <;> simp [seedOffset] <;> omega
  · have hb := hh.resolve_left (not_not.mpr rfl)
    cases b <;> cases side <;> simp_all [seedOffset] <;> omega
  · have hb : (2*n+1)*(j+1) ≤ (2*n+1)*w := Nat.mul_le_mul_left _ hw
    rw [Nat.mul_succ] at hb
    right
    cases b <;> cases side <;> simp [seedOffset] <;> omega

private theorem flip_cell_range (n j w : ℕ) (side : Bool) :
    (2*n+1)*w+2*n < seedOffset n j side ∨
      seedOffset n j side+n ≤ (2*n+1)*w+2*n := by
  by_cases hw : w < j
  · have hb : (2*n+1)*(w+1) ≤ (2*n+1)*j := Nat.mul_le_mul_left _ hw
    rw [Nat.mul_succ] at hb
    left
    cases side <;> simp [seedOffset] <;> omega
  · have hb : (2*n+1)*j ≤ (2*n+1)*w := Nat.mul_le_mul_left _ (by omega)
    right
    cases side <;> simp [seedOffset] <;> omega

private theorem seedInjection_wireKeys_ext {n : ℕ} {a b : WireKeys n} (hk : a.key=b.key) (hf : a.flip=b.flip) :
    a=b := by cases a; cases b; simp_all

/-- Replacing an indexed seed slice in the bit tape changes only that seed
field, for every decoded wire and both point-and-permute tags. -/
theorem installSeed_rawKey (n j : ℕ) (side : Bool) (before after : Str)
    (h : before.length=seedOffset n j side) (old new : Label n) :
    rawKey n (before ++ List.ofFn new ++ after) =
      setSeed (rawKey n (before ++ List.ofFn old ++ after)) j side new := by
  funext w
  apply seedInjection_wireKeys_ext
  · funext b i
    by_cases he : w=j ∧ b=side
    · obtain ⟨rfl,rfl⟩ := he
      simp only [setSeed,if_pos (show w=w ∧ b=b from ⟨rfl,rfl⟩)]
      change (before ++ List.ofFn new ++ after).getD (seedOffset n w b+i.val) false = _
      exact installed_bit_on before after h new i
    · simp only [setSeed,if_neg he]
      change (before ++ List.ofFn new ++ after).getD (seedOffset n w b+i.val) false =
        (before ++ List.ofFn old ++ after).getD (seedOffset n w b+i.val) false
      exact installed_bit_off before after h new old _ (key_cell_range n j w side b i (not_and_or.mp he))
  · simp only [setSeed,rawKey]
    exact installed_bit_off before after h new old _ (flip_cell_range n j w side)

end PPSLattice.GarbRows

end FILE_GarbSeedInjection

section FILE_GarbSeedOverwrite

set_option autoImplicit false
set_option maxHeartbeats 1600000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def overwriteSeed {n : ℕ} (tape : Str) (j : ℕ) (side : Bool) (value : Label n) : Str :=
  let off := seedOffset n j side
  tape.take off ++ List.ofFn value ++ tape.drop (off+n)

/-- Replacing a separately sampled placeholder by the fresh oracle key
preserves the original fair setup or challenge tape law. -/
theorem fairTape_overwriteSeed (n count j : ℕ) (side : Bool) (hj : j < count) :
    (PMF.uniformOfFintype (Label n)).bind (fun key =>
      (AvgPHETH.uniformDist ((2*n+1)*count)).map (fun bits => overwriteSeed bits j side key)) =
      AvgPHETH.uniformDist ((2*n+1)*count) := by
  let off := seedOffset n j side
  let tail := (2*n+1)*count-(off+n)
  let draw := PMF.uniformOfFintype (Label n)
  have hWhole := fairTape_split_seed n count j side hj
  conv_lhs => arg 2; ext key; rw [← hWhole]
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def]
  have hFrame (key old : Label n) (pre : Str) (hp : pre ∈ (AvgPHETH.uniformDist off).support)
      (rest : Str) :
      overwriteSeed (pre ++ List.ofFn old ++ rest) j side key = pre ++ List.ofFn key ++ rest := by
    have hLen := uniform_length _ _ hp
    have hTake : (pre ++ (List.ofFn old ++ rest)).take off = pre := hLen ▸ List.take_left
    have hBlock : (pre ++ List.ofFn old).length = off+n := by simp [hLen]
    have hDrop : (pre ++ List.ofFn old ++ rest).drop (off+n) = rest := hBlock ▸ List.drop_left
    unfold overwriteSeed
    dsimp only
    rw [List.append_assoc pre,hTake,← List.append_assoc pre,hDrop]
  have hOld (key old : Label n) :
      ((AvgPHETH.uniformDist off).bind fun pre => (AvgPHETH.uniformDist tail).map
        (fun rest => overwriteSeed (pre ++ List.ofFn old ++ rest) j side key)) =
      ((AvgPHETH.uniformDist off).bind fun pre => (AvgPHETH.uniformDist tail).map
        (fun rest => pre ++ List.ofFn key ++ rest)) := by
    apply bind_congr_support
    intro pre hp
    congr 1
    funext rest
    exact hFrame key old pre hp rest
  change (draw.bind (fun key => draw.bind (fun old =>
    (AvgPHETH.uniformDist off).bind fun pre => (AvgPHETH.uniformDist tail).map
      (fun rest => overwriteSeed (pre ++ List.ofFn old ++ rest) j side key)))) = _
  simp_rw [hOld,PMF.bind_const]
  exact hWhole

/-- The native tape overwrite changes precisely one indexed seed. -/
theorem rawKey_overwriteSeed {n : ℕ} (tape : Str) (j : ℕ) (side : Bool) (key : Label n)
    (h : seedOffset n j side+n ≤ tape.length) :
    rawKey n (overwriteSeed tape j side key) = setSeed (rawKey n tape) j side key := by
  let off := seedOffset n j side
  let pre := tape.take off
  let post := tape.drop (off+n)
  let old : Label n := fun i => (tape.drop off).getD i.val false
  have hp : pre.length=off := by
    simp [pre,List.length_take,Nat.min_eq_left (show off ≤ tape.length by omega)]
  have hOld : List.ofFn old = (tape.drop off).take n := by
    apply List.ext_getElem
    · have hLen : n ≤ (tape.drop off).length := by
        rw [List.length_drop]
        omega
      simpa using hLen
    · intro i hi hj
      simp only [List.getElem_ofFn,old,List.getElem_take]
      exact List.getD_eq_getElem _ _ _
  have hTape : tape = pre ++ List.ofFn old ++ post := by
    rw [hOld]
    change tape = tape.take off ++ (tape.drop off).take n ++ tape.drop (off+n)
    have hh : tape.drop (off+n) = (tape.drop off).drop n := by simp [List.drop_drop]
    rw [List.append_assoc,hh,List.take_append_drop,List.take_append_drop]
  unfold overwriteSeed
  change rawKey n (pre ++ List.ofFn key ++ post)=_
  rw [installSeed_rawKey n j side pre post hp old key,← hTape]

theorem fullKey_overwriteSetup {n : ℕ} (raw coins : Str) (ell j : ℕ) (side : Bool)
    (key : Label n) (hj : j < ell) (h : seedOffset n j side+n ≤ raw.length) :
    fullKey n ell (overwriteSeed raw j side key) coins =
      setSeed (fullKey n ell raw coins) j side key := by
  funext w
  by_cases hw : w < ell
  · have hFull : fullKey n ell (overwriteSeed raw j side key) coins w =
        (setSeed (rawKey n raw) j side key) w := by
      rw [fullKey,if_pos hw,rawKey_overwriteSeed _ _ _ _ h]
    rw [hFull]
    simp [setSeed,fullKey,hw]
  · have he : w ≠ j := by omega
    simp [fullKey,hw,setSeed,he]

theorem fullKey_overwriteInternal {n : ℕ} (raw coins : Str) (ell j : ℕ) (side : Bool)
    (key : Label n) (hj : ell ≤ j) (h : seedOffset n (j-ell) side+n ≤ coins.length) :
    fullKey n ell raw (overwriteSeed coins (j-ell) side key) =
      setSeed (fullKey n ell raw coins) j side key := by
  funext w
  by_cases hw : w < ell
  · have he : w ≠ j := by omega
    simp [fullKey,hw,setSeed,he]
  · have hw' : ell ≤ w := by omega
    have he : (w-ell=j-ell) ↔ w=j := by omega
    have hFull : fullKey n ell raw (overwriteSeed coins (j-ell) side key) w =
        (setSeed (rawKey n coins) (j-ell) side key) (w-ell) := by
      rw [fullKey,if_neg hw,rawKey_overwriteSeed _ _ _ _ h]
    rw [hFull]
    simp [setSeed,fullKey,hw,he]

end PPSLattice.GarbRows

end FILE_GarbSeedOverwrite

section FILE_GarbSeedBanks

set_option autoImplicit false
set_option maxHeartbeats 1900000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def placeOracleKey {n : ℕ} (ell p g slot : ℕ) (side : Bool) (key : Label n)
    (tapes : Str × Str) : Str × Str :=
  if slot<ell then
    if slot<p then (overwriteSeed tapes.1 slot side key,tapes.2) else tapes
  else if slot-ell<g then (tapes.1,overwriteSeed tapes.2 (slot-ell) side key) else tapes

/-- Placing the designated oracle key in either bank preserves the entire
joint fair tape law. This also covers padding guesses that select no wire. -/
theorem placeOracleKey_preserves (n ell p g slot : ℕ) (side : Bool) :
    let keyLaw := PMF.uniformOfFintype (Label n)
    let setup := AvgPHETH.uniformDist ((2*n+1)*p)
    let inner := AvgPHETH.uniformDist ((2*n+1)*g)
    let both := setup.bind fun a => inner.map (a, ·)
    (keyLaw.bind fun key => both.map (placeOracleKey ell p g slot side key)) = both := by
  dsimp only
  let A := AvgPHETH.uniformDist ((2*n+1)*p)
  let B := AvgPHETH.uniformDist ((2*n+1)*g)
  let D := PMF.uniformOfFintype (Label n)
  change (D.bind fun key => (A.bind (fun a => B.map (a, ·))).map
    (placeOracleKey ell p g slot side key)) = _
  unfold placeOracleKey
  by_cases h : slot<ell
  · by_cases hp : slot<p
    · simp only [if_pos h,if_pos hp,PMF.map_bind,PMF.map_comp,Function.comp_def]
      have hLaw : (D.bind fun key => A.map (fun a => overwriteSeed a slot side key))=A :=
        fairTape_overwriteSeed n p slot side hp
      change (D.bind fun key => A.bind fun a => B.map (overwriteSeed a slot side key,·)) =
        A.bind (fun a => B.map (a,·))
      conv_rhs => rw [← hLaw]
      simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
    · simp only [if_pos h,if_neg hp]
      exact Eq.trans (congrArg (PMF.bind D) (funext fun _ => PMF.map_id _)) (PMF.bind_const _ _)
  · by_cases hg : slot-ell<g
    · simp only [if_neg h,if_pos hg,PMF.map_bind,PMF.map_comp,Function.comp_def]
      have hLaw : (D.bind fun key => B.map (fun b => overwriteSeed b (slot-ell) side key))=B :=
        fairTape_overwriteSeed n g (slot-ell) side hg
      rw [PMF.bind_comm D A]
      congr 1
      funext a
      change _ = B.map (a, ·)
      conv_rhs => rw [← hLaw]
      simp only [PMF.map_bind,PMF.map_comp,Function.comp_def]
    · simp only [if_neg h,if_neg hg]
      exact Eq.trans (congrArg (PMF.bind D) (funext fun _ => PMF.map_id _)) (PMF.bind_const _ _)

theorem placeOracleKey_at_input {n : ℕ} (ell p g slot : ℕ) (side : Bool) (key : Label n)
    (tapes : Str × Str) (hj : slot<ell) (hp : ell ≤ p)
    (hBits : seedOffset n slot side+n ≤ tapes.1.length) :
    let raw := placeOracleKey ell p g slot side key tapes
    fullKey n ell raw.1 raw.2 = setSeed (fullKey n ell tapes.1 tapes.2) slot side key := by
  dsimp only
  simp only [placeOracleKey,if_pos hj,if_pos (hj.trans_le hp)]
  exact fullKey_overwriteSetup _ _ _ _ _ _ hj hBits

theorem placeOracleKey_at_internal {n : ℕ} (ell p g slot : ℕ) (side : Bool) (key : Label n)
    (tapes : Str × Str) (hj : ell ≤ slot) (hg : slot-ell<g)
    (hBits : seedOffset n (slot-ell) side+n ≤ tapes.2.length) :
    let raw := placeOracleKey ell p g slot side key tapes
    fullKey n ell raw.1 raw.2 = setSeed (fullKey n ell tapes.1 tapes.2) slot side key := by
  dsimp only
  simp only [placeOracleKey,if_neg (not_lt_of_ge hj),if_pos hg]
  exact fullKey_overwriteInternal _ _ _ _ _ _ hj hBits

end PPSLattice.GarbRows

end FILE_GarbSeedBanks

section FILE_GarbReplayExposure

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- Publishing the chosen input labels cannot expose the dummy on an
unselected side or at an internal wire. -/
theorem tapeLabels_setSeed_input {n : ℕ} (K : ℕ → WireKeys n) (x : Str)
    (slot : ℕ) (side : Bool) (dummy : Label n)
    (h : ¬(slot<x.length ∧ x.getD slot false=side)) :
    tapeLabels (setSeed K slot side dummy) x = tapeLabels K x := by
  apply List.ext_getElem
  · simp [tapeLabels]
  · intro k hk₁ hk₂
    have hk : k<x.length := by simpa [tapeLabels] using hk₁
    simp only [tapeLabels,List.getElem_mapIdx]
    rw [← List.getD_eq_getElem x false hk]
    apply setSeed_active_label
    intro he
    have hSlot := he.1
    subst k
    exact h ⟨hk,he.2⟩

/-- An input-side guess for the exposed active label cannot be selected later
as a target hidden key, irrespective of which valid circuit is chosen. -/
theorem electedKey_exposed_input_miss {n : ℕ} (K : ℕ → WireKeys n) (x : Str)
    (gs : List FixedTopology.Gate) (cut slot : ℕ) (side : Bool)
    (hs : FixedTopology.WellScoped x.length gs)
    (h : slot<x.length ∧ x.getD slot false=side) :
    electedKey K x gs cut ≠ some (slot,side) := by
  intro he
  have hHidden := (electedKey_spec K x gs cut hs slot side he).2.1
  have hSame := FixedTopology.getD_run_of_lt x gs slot h.1
  exact hHidden (hSame.trans h.2)

/-- Once phase one has accepted the input, the prefix cannot replace it
before returning a valid challenge. -/
theorem beforeChallenge_holds_input (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (tape : List (Label n)) (x st input : Str) (q : ChallengeStop n)
    (h : Sum.inr q ∈ (beforeChallenge F A n s ell raw tape 1 x st input).support) :
    q.input=x := by
  have hf := fallbackBefore_not_request q
  induction tape generalizing st input with
  | nil => exact (hf h).elim
  | cons nonce tape ih =>
    rw [beforeChallenge] at h
    obtain ⟨m,_,hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    cases hd : decGMove m.2 with
    | query C =>
      cases C with
      | none => exact ih _ _ (by simpa only [hd] using hm)
      | some C =>
        by_cases hC : circSize C ≤ s
        · simp only [hd,if_pos hC] at hm
          obtain ⟨w,_,hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
          exact ih _ _ hw
        · exact ih _ _ (by simpa only [hd,if_neg hC] using hm)
    | input x' => exact (hf (by simpa [hd] using hm)).elim
    | circ C =>
      cases C with
      | none => exact (hf (by simpa only [hd] using hm)).elim
      | some C =>
        by_cases hC : circSize C ≤ s
        · simp only [hd,true_and,if_pos hC,PMF.support_pure,Set.mem_singleton_iff] at hm
          exact congrArg ChallengeStop.input (Sum.inr.inj hm)
        · exact (hf (by simpa [hd,hC] using hm)).elim
    | guess b => exact (hf (by simpa [hd] using hm)).elim

end PPSLattice.GarbRows

end FILE_GarbReplayExposure

section FILE_GarbRealReplayWords

set_option autoImplicit false
set_option maxHeartbeats 2600000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

private theorem wireKeys_extensional {n : ℕ} {a b : WireKeys n}
    (h₁ : a.key=b.key) (h₂ : a.flip=b.flip) : a=b := by
  cases a
  cases b
  simp_all

theorem setSeed_restore {n : ℕ} (K : ℕ → WireKeys n) (slot : ℕ) (side : Bool) (key : Label n) :
    setSeed (setSeed K slot side key) slot side ((K slot).key side) = K := by
  funext w
  apply wireKeys_extensional
  · funext b
    by_cases h : w=slot ∧ b=side
    · obtain ⟨rfl,rfl⟩ := h
      simp [setSeed]
    · simp [setSeed,h]
  · rfl

@[simp] theorem setSeed_key_protected {n : ℕ} (K : ℕ → WireKeys n)
    (slot : ℕ) (side : Bool) (key : Label n) :
    (setSeed K slot side key slot).key side=key := by simp [setSeed]

theorem inputBits_overwrite_safe {n : ℕ} (s ell slot : ℕ) (side : Bool)
    (raw x : Str) (key : Label n)
    (hTape : seedOffset n slot side+n ≤ raw.length)
    (hSide : ¬(slot<x.length ∧ x.getD slot false=side)) :
    inputBits n s ell (overwriteSeed raw slot side key) x = inputBits n s ell raw x := by
  unfold inputBits
  rw [rawKey_overwriteSeed _ _ _ _ hTape,tapeLabels_setSeed_input _ _ _ _ _ hSide]

theorem electedKey_setSeed {n : ℕ} (K : ℕ → WireKeys n) (x : Str)
    (gs : List FixedTopology.Gate) (cut slot : ℕ) (side : Bool) (key : Label n) :
    electedKey (setSeed K slot side key) x gs cut = electedKey K x gs cut := by
  unfold electedKey
  split
  · simp only [activeRowAt,row,wireLabel_color,hiddenPortAt,portKeyAt,setSeed]
    rfl
  · rfl

theorem auxReplay_actual_setup {n : ℕ} (F : PRFFunction n) (nonce raw internal : Str)
    (s ell slot : ℕ) (side : Bool) (key : Label n) (C : RestrictedDec.Circuit)
    (hSlot : slot<ell) (hTape : seedOffset n slot side+n ≤ raw.length) :
    let plan := FixedTopology.compile ell s C
    renderOracleCircuit F nonce (fullKey n ell raw internal) (List.replicate ell false)
      plan.1 plan.2 slot side (F key) 0 [] =
      realBits F nonce (fullKey n ell (overwriteSeed raw slot side key) internal) ell s C := by
  let K := fullKey n ell raw internal
  let K' := fullKey n ell (overwriteSeed raw slot side key) internal
  let plan := FixedTopology.compile ell s C
  have hKey : K'=setSeed K slot side key := fullKey_overwriteSetup raw internal ell slot side key hSlot hTape
  have hBack : setSeed K' slot side ((K slot).key side)=K := by rw [hKey,setSeed_restore]
  have hActual : (K' slot).key side=key := by rw [hKey,setSeed_key_protected]
  have h := renderOracleAux_setup F nonce K' (List.replicate ell false) plan.1 plan.2 slot side
    ((K slot).key side) (by simpa using hSlot)
  rw [hBack,hActual,List.length_replicate] at h
  simpa only [realBits,List.append_assoc] using h

theorem auxReplay_actual_unused {n : ℕ} (F : PRFFunction n) (nonce raw internal : Str)
    (s ell : ℕ) (side : Bool) (O : Str → Label (n+1)) (C : RestrictedDec.Circuit) (he : 0<ell) :
    let plan := FixedTopology.compile ell s C
    renderOracleCircuit F nonce (fullKey n ell raw internal) (List.replicate ell false)
      plan.1 plan.2 (ell+plan.1.length) side O 0 [] =
      realBits F nonce (fullKey n ell raw internal) ell s C := by
  let plan := FixedTopology.compile ell s C
  let K := fullKey n ell raw internal
  have hScope : FixedTopology.WellScoped (List.replicate ell false).length plan.1 := by
    rw [List.length_replicate]
    exact (FixedTopology.compile_wellScoped ell s C he).1
  have h := renderOracleAux_unused F nonce K (List.replicate ell false) plan.1 plan.2
    (ell+plan.1.length) side O (by simp) hScope
  rw [List.length_replicate] at h
  simpa only [realBits,List.append_assoc] using h

/-- On a successful hidden-slot guess, the rendered challenge uses exactly the
original ciphertext for the appropriate cut in the real PRF world. -/
theorem challengeReplay_actual {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (slot : ℕ) (side : Bool) (key : Label n) (cut phaseCut : ℕ)
    (randomRows : List (Table (n+1))) (hScope : FixedTopology.WellScoped x.length gs)
    (hHit : electedKey K x gs cut=some (slot,side)) (hCut : cut≤phaseCut) :
    let actual := setSeed K slot side key
    renderOracleCircuit F nonce K x gs outs slot side (F key) phaseCut randomRows =
      nonce ++ (hybridTraceFromRows F nonce actual phaseCut 0 x gs randomRows).flatMap tableWord ++
        realOutputMasks actual outs := by
  let actual := setSeed K slot side key
  have hActual : electedKey actual x gs cut=some (slot,side) := by
    rw [show actual=setSeed K slot side key from rfl,electedKey_setSeed]
    exact hHit
  obtain ⟨_,hHidden,hOrigin⟩ := electedKey_spec actual x gs cut hScope slot side hActual
  have h := renderOracleCircuit_actual F nonce actual x gs outs slot side ((K slot).key side)
    phaseCut randomRows hScope hHidden (fun i r hs => (hOrigin i r hs).trans_le hCut)
  change renderOracleCircuit F nonce (setSeed (setSeed K slot side key) slot side ((K slot).key side))
    x gs outs slot side (F ((setSeed K slot side key slot).key side)) phaseCut randomRows = _ at h
  rw [setSeed_restore,setSeed_key_protected] at h
  exact h

end PPSLattice.GarbRows

end FILE_GarbRealReplayWords

section FILE_GarbKeyTapePrefix

set_option autoImplicit false
set_option maxHeartbeats 2100000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

private theorem str_getD_take_below (s : Str) (i cap : ℕ) (hi : i<cap) :
    (s.take cap).getD i false=s.getD i false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hi]

/-- An allocated bank may contain unused tail blocks. Decoding a wire below
the used length does not depend on any of those blocks. -/
theorem rawKey_take_prefix (n k j : ℕ) (raw : Str) (hj : j<k) :
    rawKey n (raw.take ((2*n+1)*k)) j=rawKey n raw j := by
  have hb : (2*n+1)*(j+1) ≤ (2*n+1)*k := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at hb
  have hK : (rawKey n (raw.take ((2*n+1)*k)) j).key = (rawKey n raw j).key := by
    funext b i
    unfold rawKey
    dsimp only
    apply str_getD_take_below
    have hi := i.isLt
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  have hF : (rawKey n (raw.take ((2*n+1)*k)) j).flip = (rawKey n raw j).flip := by
    unfold rawKey
    dsimp only
    exact str_getD_take_below _ _ _ (by omega)
  cases hL : rawKey n (raw.take ((2*n+1)*k)) j with
  | mk kl fl =>
    cases hR : rawKey n raw j with
    | mk kr fr => simp only [hL,hR] at hK hF; simp_all

theorem fullKey_take_prefix (n ell g w : ℕ) (raw internal : Str) (hw : w<ell+g) :
    fullKey n ell (raw.take ((2*n+1)*ell)) (internal.take ((2*n+1)*g)) w =
      fullKey n ell raw internal w := by
  by_cases h : w<ell
  · simpa only [fullKey,if_pos h] using rawKey_take_prefix n ell w raw h
  · have he : w-ell<g := by omega
    simpa only [fullKey,if_neg h] using rawKey_take_prefix n g (w-ell) internal he

/-- The guarded renderer reads only the used wire-key prefixes, including
output decoding bits. This lets native adversaries draw a fixed budget. -/
theorem renderOracleCircuit_key_congr {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K L : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (slot : ℕ) (side : Bool) (O : Str → Label (n+1)) (cut : ℕ) (rs : List (Table (n+1)))
    (hs : FixedTopology.WellScoped x.length gs) (ho : ∀ i ∈ outs,i<x.length+gs.length)
    (h : ∀ i<x.length+gs.length, K i=L i) :
    renderOracleCircuit F nonce K x gs outs slot side O cut rs =
      renderOracleCircuit F nonce L x gs outs slot side O cut rs := by
  have hg (i : Fin gs.length) :
      oracleHybridTable F nonce K x gs slot side O cut i (rs.getD i.val (fun _ _ => false)) =
      oracleHybridTable F nonce L x gs slot side O cut i (rs.getD i.val (fun _ _ => false)) := by
    obtain ⟨hl,hr⟩ := scoped_cell gs x.length i hs
    have hi := i.isLt
    have hL := h gs[i].left (by omega)
    have hR := h gs[i].right (by omega)
    have hW := h (x.length+i.val) (by omega)
    funext r
    simp only [oracleHybridTable,activeRowAt,realOracleRow,addressedPad,hL,hR,hW]
    rfl
  have hout : realOutputMasks K outs=realOutputMasks L outs := by
    unfold realOutputMasks
    apply List.map_congr_left
    intro i hi
    rw [h i (ho i hi)]
  unfold renderOracleCircuit
  simp only [hout,hg]

/-- The marker also depends only on the gates' source wire positions. -/
theorem electedKey_key_congr {n : ℕ} (K L : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate)
    (cut : ℕ) (hs : FixedTopology.WellScoped x.length gs) (h : ∀ i<x.length+gs.length, K i=L i) :
    electedKey K x gs cut=electedKey L x gs cut := by
  unfold electedKey
  by_cases hI : cut/4 < gs.length
  · simp only [dif_pos hI]
    let i : Fin gs.length := ⟨cut/4,hI⟩
    obtain ⟨hl,hr⟩ := scoped_cell gs x.length i hs
    have hi := i.isLt
    have hL := h gs[i].left (by omega)
    have hR := h gs[i].right (by omega)
    change (if _ then _ else _) = (if _ then _ else _)
    simp only [activeRowAt,hiddenPortAt,portKeyAt,show (⟨cut/4,hI⟩ : Fin gs.length)=i from rfl,hL,hR]
  · simp only [dif_neg hI]

end PPSLattice.GarbRows

end FILE_GarbKeyTapePrefix

section FILE_GarbSelectedPrefix

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

abbrev AuxiliaryPolicy (n : ℕ) := Label n → RestrictedDec.Circuit → PMF Str

def activeGuess (x : Str) (slot : ℕ) (side : Bool) : Prop :=
  slot < x.length ∧ x.getD slot false=side

instance (x : Str) (slot : ℕ) (side : Bool) : Decidable (activeGuess x slot side) :=
  inferInstanceAs (Decidable (slot < x.length ∧ x.getD slot false=side))

/-- Stop the replay immediately if the protected setup side would be
exposed. An unmarked or rejected path never sends a challenge ciphertext. -/
noncomputable def beforeSelected (A : RestrictedDec.Adversary) (n s ell : ℕ)
    (inp : Str → Str) (aux : AuxiliaryPolicy n) (slot : ℕ) (side : Bool) :
    List (Label n) → ℕ → Str → Str → Str → PMF (Option (ChallengeStop n))
  | [],_,_,_,_ => PMF.pure none
  | nonce::tail,ph,x,st,input =>
    (A.activate n st input).bind fun out =>
      match decGMove out.2 with
      | .query (some C) =>
        if circSize C ≤ s then
          (aux nonce C).bind (beforeSelected A n s ell inp aux slot side tail ph x out.1)
        else beforeSelected A n s ell inp aux slot side tail ph x out.1 []
      | .query none => beforeSelected A n s ell inp aux slot side tail ph x out.1 []
      | .input in' =>
        if ph=0 ∧ in'.length=ell ∧ ¬activeGuess in' slot side then
          beforeSelected A n s ell inp aux slot side tail 1 in' out.1 (inp in')
        else PMF.pure none
      | .circ (some C) =>
        if ph=1 ∧ circSize C ≤ s then PMF.pure (some ⟨x,out.1,C,nonce,tail⟩) else PMF.pure none
      | _ => PMF.pure none

/-- Aborting on an exposed guess preserves every continuation that could
accept only on an inactive side. This is a comparison inside the adaptive
prefix, before the exact challenge law is selected. -/
theorem beforeSelected_discard_exposed (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (slot : ℕ) (side : Bool)
    (H : ChallengeStop n → PMF Bool)
    (hH : ∀ q, activeGuess q.input slot side → H q=PMF.pure false)
    (tape : List (Label n)) (ph : ℕ) (x st input : Str) :
    (beforeSelected A n s ell (inputBits n s ell raw)
      (fun nonce C => circuitWithNonce F n s ell raw (List.ofFn nonce) C)
      slot side tape ph x st input).bind (fun q => q.elim (PMF.pure false) H) =
      (beforeChallenge F A n s ell raw tape ph x st input).bind (fun q => q.elim (fun _ => PMF.pure false) H) := by
  let test := fun q : Bool ⊕ ChallengeStop n => q.elim (fun _ => PMF.pure false) H
  have hFall := fallbackBefore_bind_false n H
  change PMF.bind _ test = _ at hFall
  change _ = (beforeChallenge F A n s ell raw tape ph x st input).bind test
  induction tape generalizing ph x st input with
  | nil => simp only [beforeSelected,beforeChallenge,PMF.pure_bind,Option.elim_none,hFall]
  | cons nonce tape ih =>
    simp only [beforeSelected,beforeChallenge,PMF.bind_bind]
    congr 1
    funext r
    cases decGMove r.2 with
    | query C =>
      cases C with
      | none => exact ih _ _ _ _
      | some C =>
        by_cases hC : circSize C ≤ s
        · simp only [if_pos hC,PMF.bind_bind,ih]
        · simp only [if_neg hC,ih]
    | input x' =>
      by_cases hx : ph=0 ∧ x'.length=ell
      · by_cases hb : activeGuess x' slot side
        · simp only [hx.1,hx.2,hb,true_and,not_true_eq_false,if_false,if_true,PMF.pure_bind,Option.elim_none]
          rw [← PMF.bind_const (beforeChallenge F A n s ell raw tape 1 x' r.1
            (inputBits n s ell raw x')) (PMF.pure false)]
          apply bind_congr_support
          intro q hq
          cases q with
          | inl b => rfl
          | inr q =>
            have hh := beforeChallenge_holds_input F A n s ell raw tape x' r.1
              (inputBits n s ell raw x') q hq
            exact (hH q (hh ▸ hb)).symm
        · simp only [hx.1,hx.2,hb,true_and,not_false_eq_true,if_true,ih]
      · have hx' : ¬(ph=0 ∧ x'.length=ell ∧ ¬activeGuess x' slot side) := fun h => hx ⟨h.1,h.2.1⟩
        simp only [if_neg hx,if_neg hx',PMF.pure_bind,Option.elim_none,hFall]
    | circ C =>
      cases C with
      | none => simp only [PMF.pure_bind,Option.elim_none,hFall]
      | some C =>
        by_cases hC : ph=1 ∧ circSize C ≤ s
        · simp only [if_pos hC,PMF.pure_bind,Option.elim_some,test,Sum.elim_inr]
        · simp only [if_neg hC,PMF.pure_bind,Option.elim_none,hFall]
    | guess b =>
      by_cases hp : ph=2
      · simp only [if_pos hp,PMF.pure_bind,Option.elim_none,test,Sum.elim_inl]
      · simp only [if_neg hp,PMF.pure_bind,Option.elim_none,hFall]

end PPSLattice.GarbRows

end FILE_GarbSelectedPrefix

section FILE_GarbRealPrefix

set_option autoImplicit false
set_option maxHeartbeats 2400000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem beforeSelected_congr (A : RestrictedDec.Adversary) (n s ell : ℕ)
    (inp inp' : Str → Str) (aux aux' : AuxiliaryPolicy n) (slot : ℕ) (side : Bool)
    (hIn : ∀ x, x.length=ell → ¬activeGuess x slot side → inp x=inp' x)
    (hAux : ∀ q C, circSize C ≤ s → aux q C=aux' q C)
    (tape : List (Label n)) (ph : ℕ) (x st input : Str) :
    beforeSelected A n s ell inp aux slot side tape ph x st input =
      beforeSelected A n s ell inp' aux' slot side tape ph x st input := by
  induction tape generalizing ph x st input with
  | nil => rfl
  | cons nonce tape ih =>
    rw [beforeSelected,beforeSelected]
    congr 1
    funext r
    cases decGMove r.2 with
    | query C =>
      cases C with
      | none => exact ih _ _ _ _
      | some C =>
        by_cases hc : circSize C ≤ s
        · simp only [if_pos hc,hAux _ _ hc]
          congr 1
          funext ct
          exact ih _ _ _ _
        · simp only [if_neg hc,ih]
    | input xx =>
      by_cases hx : ph=0 ∧ xx.length=ell ∧ ¬activeGuess xx slot side
      · simp only [if_pos hx,hIn xx hx.2.1 hx.2.2,ih]
      · simp only [if_neg hx]
    | circ C => cases C <;> rfl
    | guess b => rfl

noncomputable def auxiliaryReplayLaw (F : PRFFamily) (n s ell : ℕ) (raw : Str)
    (slot : ℕ) (side : Bool) (O : Str → Label (n+1)) : AuxiliaryPolicy n :=
  fun nonce C =>
    let plan := FixedTopology.compile ell s C
    let targetSlot := if slot<ell then slot else ell+plan.1.length
    (AvgPHETH.uniformDist ((2*n+1)*plan.1.length)).map fun internal =>
      renderOracleCircuit (F n) (List.ofFn nonce) (fullKey n ell raw internal)
        (List.replicate ell false) plan.1 plan.2 targetSlot side O 0 []

def replaySetupBank {n : ℕ} (raw : Str) (ell slot : ℕ) (side : Bool) (key : Label n) : Str :=
  if slot<ell then overwriteSeed raw slot side key else raw

theorem auxiliaryReplayLaw_actual (F : PRFFamily) (n s ell : ℕ) (raw : Str)
    (slot : ℕ) (side : Bool) (key : Label n) (he : 0<ell)
    (hTape : slot<ell → seedOffset n slot side+n ≤ raw.length)
    (nonce : Label n) (C : RestrictedDec.Circuit) :
    auxiliaryReplayLaw F n s ell raw slot side (F n key) nonce C =
      circuitWithNonce F n s ell (replaySetupBank raw ell slot side key) (List.ofFn nonce) C := by
  unfold auxiliaryReplayLaw circuitWithNonce replaySetupBank
  by_cases hS : slot<ell
  · simp only [if_pos hS]
    congr 1
    funext internal
    exact auxReplay_actual_setup (F n) (List.ofFn nonce) raw internal s ell slot side key C hS (hTape hS)
  · simp only [if_neg hS]
    congr 1
    funext internal
    exact auxReplay_actual_unused (F n) (List.ofFn nonce) raw internal s ell side _ C he

theorem beforeSelected_actual (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (slot : ℕ) (side : Bool) (key : Label n)
    (he : 0<ell) (hTape : slot<ell → seedOffset n slot side+n ≤ raw.length)
    (tape : List (Label n)) (ph : ℕ) (x st reply : Str) :
    let actual := replaySetupBank raw ell slot side key
    beforeSelected A n s ell (inputBits n s ell raw) (auxiliaryReplayLaw F n s ell raw slot side (F n key))
      slot side tape ph x st reply =
    beforeSelected A n s ell (inputBits n s ell actual)
      (fun nonce C => circuitWithNonce F n s ell actual (List.ofFn nonce) C)
      slot side tape ph x st reply := by
  dsimp only
  apply beforeSelected_congr
  · intro y hy hGuard
    unfold replaySetupBank
    by_cases h : slot<ell
    · rw [if_pos h]
      exact (inputBits_overwrite_safe s ell slot side raw y key (hTape h) hGuard).symm
    · rw [if_neg h]
  · intro q C hc
    exact auxiliaryReplayLaw_actual F n s ell raw slot side key he hTape q C

end PPSLattice.GarbRows

end FILE_GarbRealPrefix

section FILE_GarbSelectedSuffix

set_option autoImplicit false
set_option maxHeartbeats 2300000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- The post-challenge phase accepts only auxiliary queries and final guesses.
Empty or invalid continuations retain the source experiment's fair fallback. -/
noncomputable def afterSelected (A : RestrictedDec.Adversary) (n s : ℕ)
    (aux : AuxiliaryPolicy n) : List (Label n) → Str → Str → PMF Bool
  | [],_,_ => PMF.uniformOfFintype Bool
  | nonce::tail,st,input =>
    (A.activate n st input).bind fun out =>
      match decGMove out.2 with
      | .query (some C) =>
        if circSize C ≤ s then (aux nonce C).bind (afterSelected A n s aux tail out.1)
        else afterSelected A n s aux tail out.1 []
      | .query none => afterSelected A n s aux tail out.1 []
      | .guess b => PMF.pure b
      | _ => PMF.uniformOfFintype Bool

theorem afterSelected_congr (A : RestrictedDec.Adversary) (n s : ℕ)
    (aux aux' : AuxiliaryPolicy n) (h : ∀ q C, circSize C ≤ s → aux q C=aux' q C)
    (tape : List (Label n)) (st input : Str) :
    afterSelected A n s aux tape st input = afterSelected A n s aux' tape st input := by
  induction tape generalizing st input with
  | nil => rfl
  | cons nonce tape ih =>
    rw [afterSelected,afterSelected]
    congr 1
    funext r
    cases decGMove r.2 with
    | query C =>
      cases C with
      | none => exact ih _ _
      | some C =>
        by_cases hc : circSize C ≤ s
        · simp only [if_pos hc,h _ _ hc]
          congr 1
          funext ct
          exact ih _ _
        · simp only [if_neg hc,ih]
    | input x => rfl
    | circ C => cases C <;> rfl
    | guess b => rfl

private theorem nonceTape_terminal (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (tape : List (Label n)) :
    replayNonceTape (nonceStep F A n s ell raw 0) tape .fallback=PMF.pure .fallback ∧
      (∀ b, replayNonceTape (nonceStep F A n s ell raw 0) tape (.guess b)=PMF.pure (.guess b)) := by
  induction tape with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons nonce tape ih => exact ⟨by simp only [replayNonceTape,nonceStep,PMF.pure_bind,ih.1],
      fun b => by simp only [replayNonceTape,nonceStep,PMF.pure_bind,ih.2 b]⟩

theorem afterSelected_reference (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (tape : List (Label n)) (x st input : Str) :
    afterSelected A n s (fun nonce C => circuitWithNonce F n s ell raw (List.ofFn nonce) C)
      tape st input =
    (replayNonceTape (nonceStep F A n s ell raw 0) tape (.active 2 x st input)).bind readGuess := by
  induction tape generalizing st input with
  | nil => simp only [afterSelected,replayNonceTape,PMF.pure_bind,readGuess]
  | cons nonce tape ih =>
    simp only [afterSelected,replayNonceTape,nonceStep,PMF.bind_bind]
    congr 1
    funext r
    have hterm := nonceTape_terminal F A n s ell raw tape
    cases decGMove r.2 with
    | query C =>
      cases C with
      | none => simpa only [PMF.pure_bind,PMF.bind_const] using ih r.1 []
      | some C =>
        by_cases hc : circSize C ≤ s
        · simp only [if_pos hc,PMF.bind_map,Function.comp_def]
          congr 1
          funext word
          exact ih r.1 word
        · simp only [if_neg hc,PMF.pure_bind,ih]
    | input y => simp only [show (2 : ℕ) ≠ 0 by decide,false_and,if_false,PMF.pure_bind,hterm.1,readGuess]
    | circ C => cases C <;> simp [hterm.1,readGuess]
    | guess b => simp [hterm.2 b,readGuess]

theorem afterSelected_actual (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (slot : ℕ) (side : Bool) (key : Label n)
    (he : 0<ell) (hTape : slot<ell → seedOffset n slot side+n ≤ raw.length)
    (tape : List (Label n)) (x st reply : Str) :
    afterSelected A n s (auxiliaryReplayLaw F n s ell raw slot side (F n key)) tape st reply =
      (replayNonceTape (nonceStep F A n s ell (replaySetupBank raw ell slot side key) 0)
        tape (.active 2 x st reply)).bind readGuess := by
  rw [← afterSelected_reference]
  exact afterSelected_congr A n s _ _
    (fun nonce C _ => auxiliaryReplayLaw_actual F n s ell raw slot side key he hTape nonce C)
    tape st reply

end PPSLattice.GarbRows

end FILE_GarbSelectedSuffix

section FILE_GarbRealFinish

set_option autoImplicit false
set_option maxHeartbeats 2500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem seedOffset_in_bank (n k j : ℕ) (side : Bool) (hj : j<k) :
    seedOffset n j side+n ≤ (2*n+1)*k := by
  have h := Nat.mul_le_mul_left (2*n+1) hj
  rw [Nat.mul_succ] at h
  cases side <;> simp [seedOffset] <;> omega

def selectedOracleWord {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (slot : ℕ) (side : Bool) (O : Str → Label (n+1)) (cut phaseCut : ℕ)
    (rows : List (Table (n+1))) : Option Str :=
  if electedKey K x gs cut=some (slot,side) then
    some (renderOracleCircuit F nonce K x gs outs slot side O phaseCut rows)
  else none

def selectedRealWord {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (slot : ℕ) (side : Bool) (cut phaseCut : ℕ)
    (rows : List (Table (n+1))) : Option Str :=
  if electedKey K x gs cut=some (slot,side) then
    some (nonce ++ (hybridTraceFromRows F nonce K phaseCut 0 x gs rows).flatMap tableWord ++ realOutputMasks K outs)
  else none

/-- The real oracle and selected source words agree, including invalid guesses. -/
theorem selectedOracleWord_actual {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (tapes : Str × Str) (x : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (p g slot : ℕ) (side : Bool) (key : Label n) (cut phaseCut : ℕ)
    (rows : List (Table (n+1))) (hScope : FixedTopology.WellScoped x.length gs)
    (hP : x.length ≤ p) (hG : gs.length ≤ g)
    (hRaw : (2*n+1)*p ≤ tapes.1.length) (hInner : (2*n+1)*g ≤ tapes.2.length)
    (hCut : cut≤phaseCut) :
    let stored := fullKey n x.length tapes.1 tapes.2
    let placed := placeOracleKey x.length p g slot side key tapes
    let actual := fullKey n x.length placed.1 placed.2
    selectedOracleWord F nonce stored x gs outs slot side (F key) cut phaseCut rows =
      selectedRealWord F nonce actual x gs outs slot side cut phaseCut rows := by
  let stored := fullKey n x.length tapes.1 tapes.2
  let placed := placeOracleKey x.length p g slot side key tapes
  let actual := fullKey n x.length placed.1 placed.2
  change selectedOracleWord F nonce stored x gs outs slot side (F key) cut phaseCut rows =
    selectedRealWord F nonce actual x gs outs slot side cut phaseCut rows
  have hPlace (h : slot<x.length+gs.length) : actual=setSeed stored slot side key := by
    by_cases hi : slot<x.length
    · exact placeOracleKey_at_input x.length p g slot side key tapes hi hP
        ((seedOffset_in_bank n p slot side (hi.trans_le hP)).trans hRaw)
    · have hI : x.length ≤ slot := le_of_not_gt hi
      have hg : slot-x.length<g := by omega
      exact placeOracleKey_at_internal x.length p g slot side key tapes hI hg
        ((seedOffset_in_bank n g (slot-x.length) side hg).trans hInner)
  have hMark : electedKey actual x gs cut = some (slot,side) ↔
      electedKey stored x gs cut = some (slot,side) := by
    constructor
    · intro h
      have hS := (electedKey_spec actual x gs cut hScope slot side h).1
      rwa [hPlace hS,electedKey_setSeed] at h
    · intro h
      have hS := (electedKey_spec stored x gs cut hScope slot side h).1
      rwa [hPlace hS,electedKey_setSeed]
  unfold selectedOracleWord selectedRealWord
  by_cases hit : electedKey stored x gs cut=some (slot,side)
  · rw [if_pos hit,if_pos (hMark.mpr hit)]
    congr 1
    have hs := (electedKey_spec stored x gs cut hScope slot side hit).1
    rw [hPlace hs]
    exact challengeReplay_actual F nonce stored x gs outs slot side key cut phaseCut rows hScope hit hCut
  · rw [if_neg hit,if_neg (fun ha => hit (hMark.mp ha))]

end PPSLattice.GarbRows

end FILE_GarbRealFinish

section FILE_GarbSelectiveReference

set_option autoImplicit false
set_option maxHeartbeats 2700000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def decodeSlot (i : ℕ) : ℕ × Bool :=
  (i/2,decide (i%2=1))

@[simp] theorem decodeSlot_of_rank (w : ℕ × Bool) :
    decodeSlot (wireSideRank w)=w := by
  obtain ⟨w,b⟩ := w
  cases b with
  | false => simp [decodeSlot,wireSideRank]
  | true => simp [decodeSlot,wireSideRank]; omega

@[simp] theorem wireSideRank_of_decode (i : ℕ) :
    wireSideRank (decodeSlot i)=i := by
  unfold decodeSlot wireSideRank
  dsimp only
  by_cases h : i%2=1
  · simp only [h,decide_true,Bool.toNat_true]
    omega
  · simp only [h,decide_false,Bool.toNat_false,Nat.add_zero]
    omega

theorem encodeMarkedSlot_eq_some {bits : ℕ} (e : Option (ℕ × Bool)) (i : Fin (2^bits)) :
    encodeMarkedSlot bits e=some i ↔ e=some (decodeSlot i.val) := by
  cases e with
  | none => simp [encodeMarkedSlot]
  | some w =>
    constructor
    · intro h
      unfold encodeMarkedSlot at h
      simp only [Option.bind_some] at h
      split at h
      · have he := congrArg (fun v : Fin (2^bits) => v.val) (Option.some.inj h)
        rw [← he,decodeSlot_of_rank]
      · contradiction
    · intro h
      obtain rfl := Option.some.inj h
      simp [encodeMarkedSlot,i.isLt]

/-- The source continuation rejects all misses before delivering a
challenge. Its scope test is automatic on reachable challenges. -/
noncomputable def finishSelected (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (cut phaseCut : ℕ) (slot : ℕ × Bool)
    (c : ChallengeStop n) : PMF Bool :=
  if c.input.length=ell ∧ 0<ell then
    let gs := FixedTopology.compile ell s c.circuit
    (AvgPHETH.uniformDist ((2*n+1)*gs.1.length)).bind fun keys =>
      let K := fullKey n ell raw keys
      if electedKey K c.input gs.1 cut=some slot then
        (AvgPHETH.uniformDist (4*(n+1)*gs.1.length)).bind fun rand =>
          let rows := readTables (n+1) gs.1.length rand
          let tables := hybridTraceFromRows (F n) (List.ofFn c.nonce) K phaseCut 0 c.input gs.1 rows
          let ct := List.ofFn c.nonce ++ tables.flatMap tableWord ++ realOutputMasks K gs.2
          (replayNonceTape (nonceStep F A n s ell raw 0) c.remaining (.active 2 c.input c.state ct)).bind
            readGuess
      else PMF.pure false
  else PMF.pure false

theorem finishSelected_activeGuess (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (cut phaseCut : ℕ) (slot : ℕ × Bool)
    (c : ChallengeStop n) (h : activeGuess c.input slot.1 slot.2) :
    finishSelected F A n s ell raw cut phaseCut slot c=PMF.pure false := by
  unfold finishSelected
  split
  · rename_i hValid
    let gs := FixedTopology.compile ell s c.circuit
    have hScope : FixedTopology.WellScoped c.input.length gs.1 := by
      rw [hValid.1]
      exact (FixedTopology.compile_wellScoped ell s c.circuit hValid.2).1
    have hMiss (keys : Str) : electedKey (fullKey n ell raw keys) c.input gs.1 cut ≠ some slot :=
      electedKey_exposed_input_miss _ _ _ _ _ _ hScope h
    have hm (keys : Str) := hMiss keys
    dsimp only [gs] at hm
    simp only [hm,if_false,PMF.bind_const]
  · rfl

theorem finishMarked_select (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (cut phaseCut bits : ℕ)
    (i : Fin (2^bits)) (out : Bool ⊕ ChallengeStop n)
    (h : ∀ c, out=.inr c → c.input.length=ell ∧ 0<ell) :
    (finishMarked F A n s ell raw cut phaseCut bits out).map
      (fun a => a.1 && decide (a.2=some i)) =
      out.elim (fun _ => PMF.pure false) (finishSelected F A n s ell raw cut phaseCut (decodeSlot i.val)) := by
  cases out with
  | inl b => simp [finishMarked,PMF.pure_map]
  | inr c =>
    simp only [finishMarked,Sum.elim_inr,finishSelected,if_pos (h c rfl),PMF.map_bind]
    congr 1
    funext keys
    let gs := FixedTopology.compile ell s c.circuit
    let K := fullKey n ell raw keys
    let mark := electedKey K c.input gs.1 cut
    by_cases hit : mark=some (decodeSlot i.val)
    · have hMark := (encodeMarkedSlot_eq_some _ i).mpr hit
      dsimp only [mark,K,gs] at hit hMark
      rw [if_pos hit]
      simp only [PMF.map_comp,Function.comp_def,hMark,decide_true,Bool.and_true]
      simp only [show (fun b : Bool => b) = id from rfl,PMF.map_id]
    · have hNo : ¬encodeMarkedSlot bits mark=some i :=
        fun hh => hit ((encodeMarkedSlot_eq_some _ i).mp hh)
      dsimp only [mark,K,gs] at hit hNo
      rw [if_neg hit]
      simp only [PMF.map_comp,Function.comp_def,hNo,decide_false,Bool.and_false,
        show (fun _ : Bool => false) = Function.const _ false from rfl,
        PMF.map_const,PMF.bind_const]

/-- One pair of independent guesses in the source hybrid, written in the
same prefix/continuation form as the native simulation. -/
noncomputable def selectedReference (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n cut phaseCut : ℕ) (slot : ℕ × Bool) : PMF Bool :=
  (A.activate n [] (BeyondDS.tup [])).bind fun r =>
    let fs := BeyondDS.untup r.2
    let s := BeyondDS.decNat (fs.getD 0 [])
    let ell := BeyondDS.decNat (fs.getD 1 [])
    if 1 ≤ s ∧ 1 ≤ ell then
      ((publicScheme F).setup n s ell).bind fun raw =>
        (nonceSupply n (A.p.eval n)).bind fun tape =>
          if tape.Nodup then
            (beforeSelected A n s ell (inputBits n s ell raw)
              (fun nonce C => circuitWithNonce F n s ell raw (List.ofFn nonce) C)
              slot.1 slot.2 tape 0 [] r.1 (encNat n)).bind
                (fun c => c.elim (PMF.pure false) (finishSelected F A n s ell raw cut phaseCut slot))
          else PMF.pure false
    else PMF.pure false

theorem selectedReference_eq (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n cut phaseCut : ℕ) (i : Fin (2^(wireSideBits A n))) :
    selectedReference F A n cut phaseCut (decodeSlot i.val) =
      (guardedMarkedGame F A n cut phaseCut).map (fun a => a.1 && decide (a.2=some i)) := by
  unfold selectedReference guardedMarkedGame
  simp only [PMF.map_bind]
  congr 1
  funext r
  split
  · rename_i hValid
    simp only [PMF.map_bind]
    congr 1
    funext raw
    congr 1
    funext tape
    split
    · rename_i hN
      simp only [PMF.map_bind]
      rw [beforeSelected_discard_exposed _ _ _ _ _ _ _ _ _
        (finishSelected_activeGuess F A n _ _ raw cut phaseCut _)]
      apply bind_congr_support
      intro out hOut
      symm
      apply finishMarked_select
      intro c hC
      rw [hC] at hOut
      exact ⟨(beforeChallenge_support F A n _ _ raw tape 0 [] r.1 (encNat n)
        (by simp) c hOut).1,hValid.2⟩
    · simp [PMF.pure_map]
  · simp only [PMF.map_comp,Function.comp_def]
    simp [PMF.map_const,show (fun _ : Bool => false) = Function.const _ false from rfl]

end PPSLattice.GarbRows

end FILE_GarbSelectiveReference

section FILE_GarbRealSelectedBank

set_option autoImplicit false
set_option maxHeartbeats 2900000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem beforeSelected_support (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (inp : Str → Str) (aux : AuxiliaryPolicy n)
    (slot : ℕ) (side : Bool) (tape : List (Label n)) (ph : ℕ)
    (x st input : Str) (hx : ph=1 → x.length=ell) (q : ChallengeStop n)
    (h : some q ∈ (beforeSelected A n s ell inp aux slot side tape ph x st input).support) :
    q.input.length=ell ∧ circSize q.circuit ≤ s ∧ q.circuit.outs.length ≤ A.p.eval n := by
  induction tape generalizing ph x st input with
  | nil => simp [beforeSelected] at h
  | cons nonce tape ih =>
    rw [beforeSelected] at h
    obtain ⟨r,hr,hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    cases hm' : decGMove r.2 with
    | query C =>
      cases C with
      | none => exact ih _ _ _ _ hx (by simpa only [hm'] using hm)
      | some C =>
        by_cases hC : circSize C ≤ s
        · simp only [hm',if_pos hC] at hm
          obtain ⟨w,_,hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
          exact ih _ _ _ _ hx hw
        · exact ih _ _ _ _ hx (by simpa only [hm',if_neg hC] using hm)
    | input y =>
      by_cases hI : ph=0 ∧ y.length=ell ∧ ¬activeGuess y slot side
      · exact ih _ _ _ _ (fun _ => hI.2.1) (by simpa only [hm',if_pos hI] using hm)
      · simp [hm',hI] at hm
    | circ C =>
      cases C with
      | none => simp [hm'] at hm
      | some C =>
        by_cases hC : ph=1 ∧ circSize C ≤ s
        · simp only [hm',if_pos hC,PMF.support_pure,Set.mem_singleton_iff] at hm
          obtain rfl := Option.some.inj hm
          exact ⟨hx hC.1,hC.2,(challenge_outputs_le _ _ hm').trans
            (activate_move_bound A n st input r hr).2⟩
        · simp [hm',hC] at hm
    | guess b => simp [hm'] at hm

/-- Real oracle simulation after a successful prefix. The padded internal
key bank and row tape are independent of the queried circuit. -/
noncomputable def finishBankOracle (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw keys rows : Str) (slot : ℕ × Bool) (cut phaseCut : ℕ)
    (O : Str → Label (n+1)) (c : ChallengeStop n) : PMF Bool :=
  let gs := FixedTopology.compile ell s c.circuit
  let K := fullKey n ell raw keys
  let randomRows := readTables (n+1) gs.1.length rows
  (selectedOracleWord (F n) (List.ofFn c.nonce) K c.input gs.1 gs.2 slot.1 slot.2 O
    cut phaseCut randomRows).elim (PMF.pure false) fun ct =>
      afterSelected A n s (auxiliaryReplayLaw F n s ell raw slot.1 slot.2 O) c.remaining c.state ct

noncomputable def finishBankReal (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw keys rows : Str) (slot : ℕ × Bool) (cut phaseCut : ℕ)
    (c : ChallengeStop n) : PMF Bool :=
  let gs := FixedTopology.compile ell s c.circuit
  let K := fullKey n ell raw keys
  let randomRows := readTables (n+1) gs.1.length rows
  (selectedRealWord (F n) (List.ofFn c.nonce) K c.input gs.1 gs.2 slot.1 slot.2
    cut phaseCut randomRows).elim (PMF.pure false) fun ct =>
      (replayNonceTape (nonceStep F A n s ell raw 0) c.remaining (.active 2 c.input c.state ct)).bind readGuess

theorem placeOracleKey_setupBank {n p g ell : ℕ} (raw keys : Str)
    (slot : ℕ) (side : Bool) (key : Label n) (hP : ell ≤ p) :
    (placeOracleKey ell p g slot side key (raw,keys)).1=replaySetupBank raw ell slot side key := by
  unfold placeOracleKey replaySetupBank
  by_cases h : slot<ell
  · simp only [if_pos h,if_pos (h.trans_le hP)]
  · simp only [if_neg h]
    split <;> rfl

theorem finishBankOracle_actual (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell p g : ℕ) (raw keys rows : Str) (slot : ℕ × Bool) (cut phaseCut : ℕ)
    (key : Label n) (c : ChallengeStop n)
    (hE : 0<ell) (hX : c.input.length=ell) (hP : ell ≤ p)
    (hG : (FixedTopology.compile ell s c.circuit).1.length ≤ g)
    (hRaw : (2*n+1)*p ≤ raw.length) (hKey : (2*n+1)*g ≤ keys.length) (hCut : cut ≤ phaseCut) :
    let placed := placeOracleKey ell p g slot.1 slot.2 key (raw,keys)
    finishBankOracle F A n s ell raw keys rows slot cut phaseCut (F n key) c =
      finishBankReal F A n s ell placed.1 placed.2 rows slot cut phaseCut c := by
  simp only [finishBankOracle,finishBankReal]
  let plan := FixedTopology.compile ell s c.circuit
  have hScope : FixedTopology.WellScoped c.input.length plan.1 :=
    hX ▸ (FixedTopology.compile_wellScoped ell s c.circuit hE).1
  have hWord := selectedOracleWord_actual (F n) (List.ofFn c.nonce) (raw,keys) c.input
    plan.1 plan.2 p g slot.1 slot.2 key cut phaseCut (readTables (n+1) plan.1.length rows)
    hScope (hX ▸ hP) hG hRaw hKey hCut
  simp only [hX] at hWord
  dsimp only [plan] at hWord
  rw [hWord]
  rw [placeOracleKey_setupBank _ _ _ _ _ hP]
  congr 1
  funext ct
  exact afterSelected_actual F A n s ell raw slot.1 slot.2 key hE
    (fun h => (seedOffset_in_bank n p slot.1 slot.2 (h.trans_le hP)).trans hRaw)
    c.remaining c.input c.state ct

/-- A complete conditional selective interaction, with fixed width tape
blocks. The outer game draws those blocks before the initial query. -/
noncomputable def selectedBankOracle (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw keys rows : Str) (slot : ℕ × Bool) (cut phaseCut : ℕ)
    (O : Str → Label (n+1)) (tape : List (Label n)) (st : Str) : PMF Bool :=
  (beforeSelected A n s ell (inputBits n s ell raw)
    (auxiliaryReplayLaw F n s ell raw slot.1 slot.2 O) slot.1 slot.2 tape 0 [] st (encNat n)).bind
      (fun q => q.elim (PMF.pure false) (finishBankOracle F A n s ell raw keys rows slot cut phaseCut O))

noncomputable def selectedBankReal (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw keys rows : Str) (slot : ℕ × Bool) (cut phaseCut : ℕ)
    (tape : List (Label n)) (st : Str) : PMF Bool :=
  (beforeSelected A n s ell (inputBits n s ell raw)
    (fun nonce C => circuitWithNonce F n s ell raw (List.ofFn nonce) C)
    slot.1 slot.2 tape 0 [] st (encNat n)).bind
      (fun q => q.elim (PMF.pure false) (finishBankReal F A n s ell raw keys rows slot cut phaseCut))

theorem selectedBankOracle_actual (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw keys rows : Str) (slot : ℕ × Bool) (cut phaseCut : ℕ)
    (key : Label n) (tape : List (Label n)) (st : Str)
    (hE : 0<ell) (hS : s ≤ A.p.eval n) (hP : ell ≤ A.p.eval n)
    (hRaw : (2*n+1)*(A.p.eval n) ≤ raw.length)
    (hKeys : (2*n+1)*(cellCap (A.p.eval n)/4) ≤ keys.length) (hCut : cut≤phaseCut) :
    let placed := placeOracleKey ell (A.p.eval n) (cellCap (A.p.eval n)/4) slot.1 slot.2 key (raw,keys)
    selectedBankOracle F A n s ell raw keys rows slot cut phaseCut (F n key) tape st =
      selectedBankReal F A n s ell placed.1 placed.2 rows slot cut phaseCut tape st := by
  simp only [selectedBankOracle,selectedBankReal]
  let cap := A.p.eval n
  let G := cellCap cap/4
  let placed := placeOracleKey ell cap G slot.1 slot.2 key (raw,keys)
  have hPlace : placed.1=replaySetupBank raw ell slot.1 slot.2 key :=
    placeOracleKey_setupBank _ _ _ _ _ hP
  have hBefore := beforeSelected_actual F A n s ell raw slot.1 slot.2 key hE
    (fun h => (seedOffset_in_bank n cap slot.1 slot.2 (h.trans_le hP)).trans hRaw) tape 0 [] st (encNat n)
  change beforeSelected A n s ell (inputBits n s ell raw)
    (auxiliaryReplayLaw F n s ell raw slot.1 slot.2 (F n key)) _ _ _ _ _ _ _ =
    beforeSelected A n s ell (inputBits n s ell (replaySetupBank raw ell slot.1 slot.2 key))
      _ _ _ _ _ _ _ _ at hBefore
  rw [← hPlace] at hBefore
  rw [← hBefore]
  apply bind_congr_support
  intro out hOut
  cases out with
  | none => rfl
  | some c =>
    obtain ⟨hx,_,ho⟩ := beforeSelected_support A n s ell (inputBits n s ell raw)
      (auxiliaryReplayLaw F n s ell raw slot.1 slot.2 (F n key)) slot.1 slot.2 tape 0 [] st (encNat n)
      (by simp) c hOut
    have hg := compile_cells_le s ell cap c.circuit hS hP ho
    have hG : (FixedTopology.compile ell s c.circuit).1.length ≤ G := by dsimp only [G]; omega
    exact finishBankOracle_actual F A n s ell cap G raw keys rows slot cut phaseCut key c
      hE hx hP hG hRaw hKeys hCut

end PPSLattice.GarbRows

end FILE_GarbRealSelectedBank

section FILE_GarbReplayActivation

set_option autoImplicit false
set_option maxHeartbeats 2350000
open Polynomial QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- The actual clipped machine fields read by the native replay controller. -/
def replayActivateWord (A : RestrictedDec.Adversary) (n : ℕ) (st reply coins : Str) : Str × Str :=
  let p := A.p.eval n
  let out := A.f (BeyondDS.tup [encNat n,st,reply,coins.take p])
  ((replayField out 0).take p,(replayField out 1).take p)

theorem replayActivateWord_law (A : RestrictedDec.Adversary) (n : ℕ) (st reply : Str) :
    (AvgPHETH.uniformDist (A.p.eval n)).map (replayActivateWord A n st reply) = A.activate n st reply := by
  unfold AvgPHETH.uniformDist RestrictedDec.Adversary.activate
  rw [PMF.map_comp]
  congr 1
  funext r
  have hf : (List.ofFn r).take (A.p.eval n) = List.ofFn r := List.take_of_length_le (by simp)
  simp [replayActivateWord,replayField,hf]

end PPSLattice.GarbRows

end FILE_GarbReplayActivation

section FILE_GarbRealPreludeDecoded

set_option autoImplicit false
set_option maxHeartbeats 4200000
open Polynomial QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

def realPreludeNonces (A : RestrictedDec.Adversary) (n : ℕ) (tape : Str) : List (Label n) :=
  (nonceWords (encNat n) (A.p.eval n) tape).map (readLabel n)

theorem realPreludeNonces_law (A : RestrictedDec.Adversary) (n : ℕ) (hn : 1 ≤ n) :
    (AvgPHETH.uniformDist (n*A.p.eval n)).map (realPreludeNonces A n) = nonceSupply n (A.p.eval n) := by
  have h := congrArg (fun p : PMF (List Str) => p.map (List.map (readLabel n)))
    (nonceWords_law n (A.p.eval n) hn)
  simp only [PMF.map_comp,Function.comp_def,List.map_map] at h
  have hLabel : (fun a : Label n => readLabel n (List.ofFn a)) = id := by
    funext a
    simpa only [List.append_nil,id_eq] using readLabel_ofFn_append a []
  rw [hLabel] at h
  have hId : (fun w : List (Label n) => w.map id) = id := funext List.map_id
  rw [hId,PMF.map_id] at h
  exact h

/-- The public branch conditions from preparation, followed by the source
selective replay with the exact decoded slot, cut, and announced dimensions. -/
noncomputable def selectedRealPrelude (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n : ℕ) (key : Label n) (ann : Str × Str × Str) (cut guess : ℕ)
    (nonces : List (Label n)) (raw keys rows : Str) : PMF Bool := by
  classical
  let s := BeyondDS.decNat ann.2.1
  let ell := BeyondDS.decNat ann.2.2
  exact if 1 ≤ n ∧ 1 ≤ s ∧ 1 ≤ ell ∧ nonces.Nodup then
    selectedBankOracle F A n s ell raw keys rows (decodeSlot guess) cut (cut+fresh.toNat)
      (F n key) nonces ann.1
  else PMF.pure false

structure RealPreludeFieldSizes (A : RestrictedDec.Adversary) (n : ℕ) (b : ReplayTapeParts) : Prop where
  announcement : b.announcement.length = A.p.eval n
  cell : b.cellGuess.length = cellBits A n
  slot : b.slotGuess.length = wireSideBits A n
  nonces : b.nonceTape.length = n*A.p.eval n
  setup : b.setupTape.length = (2*n+1)*A.p.eval n
  keys : b.keyTape.length = (2*n+1)*(cellCap (A.p.eval n)/4)
  rows : b.rowTape.length = 4*(n+1)*(cellCap (A.p.eval n)/4)

/-- This conditional obligation contains only the native local replay. All
preparation, public guards, oracle collection and entropy transports are fixed. -/
def RealPreludeReplayLaw (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n total : ℕ) : Prop :=
  ∀ (key : Label n) (b : ReplayTapeParts), RealPreludeFieldSizes A n b →
    let p := A.p.eval n
    let localWidth := (p+1)*(p+1+(2*n+1)*(cellCap p/4))
    (AvgPHETH.uniformDist localWidth).map (fun raw =>
      normalizedRealObserver A F fresh n total key {b with localTape := raw}) =
      selectedRealPrelude F A fresh n key (prepareAnnouncement A (encNat n,b.announcement))
        (decBin b.cellGuess) (decBin b.slotGuess) (realPreludeNonces A n b.nonceTape)
        b.setupTape b.keyTape b.rowTape

noncomputable def selectedRealOuter (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n : ℕ) : PMF Bool :=
  let p := A.p.eval n
  let G := cellCap p/4
  (PMF.uniformOfFintype (Label n)).bind fun key =>
  (A.activate n [] (BeyondDS.tup [])).bind fun announced =>
  (PMF.uniformOfFintype (Fin (2^(cellBits A n)))).bind fun cut =>
  (PMF.uniformOfFintype (Fin (2^(wireSideBits A n)))).bind fun guess =>
  (nonceSupply n p).bind fun nonces =>
  (AvgPHETH.uniformDist ((2*n+1)*p)).bind fun raw =>
  (AvgPHETH.uniformDist ((2*n+1)*G)).bind fun keys =>
  (AvgPHETH.uniformDist (4*(n+1)*G)).bind fun rows =>
    selectedRealPrelude F A fresh n key (canonicalAnnouncement announced) cut.val guess.val
      nonces raw keys rows

private theorem semanticIndexBind {β : Type} (d : ℕ) (k : ℕ → PMF β) :
    (AvgPHETH.uniformDist d).bind (fun bits => k (decBin bits)) =
      (PMF.uniformOfFintype (Fin (2^d))).bind (fun i => k i.val) := by
  change (AvgPHETH.uniformDist d).bind (k ∘ decBin) = _
  rw [← PMF.bind_map,HILLBridge.uniform_decBin,PMF.bind_map]
  rfl

private theorem semanticAnnouncementBind {β : Type} (A : RestrictedDec.Adversary) (n : ℕ)
    (k : Str × Str × Str → PMF β) :
    (AvgPHETH.uniformDist (A.p.eval n)).bind
      (fun raw => k (prepareAnnouncement A (encNat n,raw))) =
      (A.activate n [] (BeyondDS.tup [])).bind (fun ann => k (canonicalAnnouncement ann)) := by
  change (AvgPHETH.uniformDist (A.p.eval n)).bind
    (k ∘ (fun raw => prepareAnnouncement A (encNat n,raw))) = _
  rw [← PMF.bind_map,prepareAnnouncement_law A n (A.p.eval n) le_rfl,PMF.bind_map]
  rfl

private theorem semanticNonceBind {β : Type} (A : RestrictedDec.Adversary) (n : ℕ) (hn : 1 ≤ n)
    (k : List (Label n) → PMF β) :
    (AvgPHETH.uniformDist (n*A.p.eval n)).bind (fun raw => k (realPreludeNonces A n raw)) =
      (nonceSupply n (A.p.eval n)).bind k := by
  change (AvgPHETH.uniformDist _).bind (k ∘ realPreludeNonces A n) = _
  rw [← PMF.bind_map,realPreludeNonces_law A n hn]

/-- Exact outer assembly. The only input is the per-instance native loop
identity with the local tape integrated out. -/
theorem realGame_eq_selectedRealOuter (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n : ℕ) (hn : 1 ≤ n)
    (hReplay : RealPreludeReplayLaw F A fresh n ((replayCollectionBudget A).eval n)) :
    realGame F (batchAdversary (prepareReplay A fresh) (straightReplay A.f (prfWord F))
      (replayCollectionBudget A)) n = selectedRealOuter F A fresh n := by
  rw [realGame_for_normalized_parts]
  unfold selectedRealOuter
  congr 1
  funext key
  let p := A.p.eval n
  let G := cellCap p/4
  let K (ann : Str × Str × Str) (cut guess : ℕ) (nonces : List (Label n))
      (raw keys rows : Str) := selectedRealPrelude F A fresh n key ann cut guess nonces raw keys rows
  calc
    _ = (AvgPHETH.uniformDist p).bind fun a =>
      (AvgPHETH.uniformDist (cellBits A n)).bind fun c =>
      (AvgPHETH.uniformDist (wireSideBits A n)).bind fun s =>
      (AvgPHETH.uniformDist (n*p)).bind fun ns =>
      (AvgPHETH.uniformDist ((2*n+1)*p)).bind fun raw =>
      (AvgPHETH.uniformDist ((2*n+1)*G)).bind fun keys =>
      (AvgPHETH.uniformDist (4*(n+1)*G)).bind fun rows =>
        K (prepareAnnouncement A (encNat n,a)) (decBin c) (decBin s)
          (realPreludeNonces A n ns) raw keys rows := by
      simp only [replayTapeProduct,PMF.map_bind,PMF.map_comp,Function.comp_def]
      apply bind_congr_support
      intro a ha
      apply bind_congr_support
      intro c hc
      apply bind_congr_support
      intro s hs
      apply bind_congr_support
      intro ns hns
      apply bind_congr_support
      intro raw hr
      apply bind_congr_support
      intro keys hk
      apply bind_congr_support
      intro rows hRows
      refine hReplay key ⟨a,c,s,ns,raw,keys,rows,[]⟩ ⟨?_,?_,?_,?_,?_,?_,?_⟩
      all_goals apply uniformDist_support_length; assumption
    _ = _ := by
      let tail (ann : Str × Str × Str) (cut guess : ℕ) (ns : List (Label n)) :=
        (AvgPHETH.uniformDist ((2*n+1)*p)).bind fun raw =>
          (AvgPHETH.uniformDist ((2*n+1)*G)).bind fun keys =>
            (AvgPHETH.uniformDist (4*(n+1)*G)).bind fun rows =>
              K ann cut guess ns raw keys rows
      change ((AvgPHETH.uniformDist p).bind fun a =>
        (AvgPHETH.uniformDist (cellBits A n)).bind fun c =>
          (AvgPHETH.uniformDist (wireSideBits A n)).bind fun s =>
            (AvgPHETH.uniformDist (n*p)).bind fun ns =>
              tail (prepareAnnouncement A (encNat n,a)) (decBin c) (decBin s)
                (realPreludeNonces A n ns)) = _
      rw [semanticAnnouncementBind A n (fun ann =>
        (AvgPHETH.uniformDist (cellBits A n)).bind fun c =>
          (AvgPHETH.uniformDist (wireSideBits A n)).bind fun s =>
            (AvgPHETH.uniformDist (n*p)).bind fun ns =>
              tail ann (decBin c) (decBin s) (realPreludeNonces A n ns))]
      congr 1
      funext ann
      rw [semanticIndexBind (cellBits A n) (fun cut =>
        (AvgPHETH.uniformDist (wireSideBits A n)).bind fun s =>
          (AvgPHETH.uniformDist (n*p)).bind fun ns =>
            tail (canonicalAnnouncement ann) cut (decBin s) (realPreludeNonces A n ns))]
      congr 1
      funext cut
      rw [semanticIndexBind (wireSideBits A n) (fun guess =>
        (AvgPHETH.uniformDist (n*p)).bind fun ns =>
          tail (canonicalAnnouncement ann) cut.val guess (realPreludeNonces A n ns))]
      congr 1
      funext guess
      rw [semanticNonceBind A n hn (tail (canonicalAnnouncement ann) cut.val guess.val)]

end PPSLattice.GarbRows

end FILE_GarbRealPreludeDecoded

section FILE_GarbNormalizedRealContext

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PPSLattice.GarbRows

open UniformPRF ReactiveTape

private theorem replay_decode_le (s : Str) : decBin s < 2^s.length := by
  induction s with
  | nil => decide
  | cons b ts ih =>
    change Nat.bit b (decBin ts) < 2^(ts.length+1)
    exact Nat.bit_lt_two_pow_succ_iff.mpr ih

private theorem replay_scaledClock_ge (n k : ℕ) :
    2*(k+cellCap k/4)+2 ≤ replayWorkClock n k := by
  unfold replayWorkClock
  let b := k+cellCap k/4+2
  have hb : b ≤ b^3 := Nat.le_self_pow (by decide : 3 ≠ 0) b
  have htwo : 2 ≤ 64*(n+2) := by omega
  exact (show 2*(k+cellCap k/4)+2 ≤ 2*b by dsimp [b]; omega).trans
    (Nat.mul_le_mul htwo hb)

private theorem replay_block_le_clock (A : RestrictedDec.Adversary) (n : ℕ) :
    A.p.eval n+1+(2*n+1)*(cellCap (A.p.eval n)/4) ≤ replayWorkClock n (A.p.eval n) := by
  let p := A.p.eval n
  let block := p+1+(2*n+1)*(cellCap p/4)
  have hsum := replayTapeWidths_le_workClock A n
  simp only [replayTapeWidths,List.sum_cons,List.sum_nil,add_zero] at hsum
  have hp : block ≤ (p+1)*block := Nat.le_mul_of_pos_left _ (by omega)
  change p+(cellBits A n+(wireSideBits A n+(n*p+((2*n+1)*p+
    ((2*n+1)*(cellCap p/4)+(4*(n+1)*(cellCap p/4)+(p+1)*block)))))) ≤ replayWorkClock n p at hsum
  change block ≤ replayWorkClock n p
  exact hp.trans (by omega)

/-- The normalized prelude supplies the exact native context and
public timing used by the per-activation real replay theorem. -/
theorem prepareReplayFromParts_realContext (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n total : ℕ) (key : Label n) (parts : ReplayTapeParts)
    (hsizes : RealPreludeFieldSizes A n parts) (hTotal : replayWorkClock n (A.p.eval n) ≤ total)
    (pool : List (Label n)) (hPool : nonceWords (encNat n) (A.p.eval n) parts.nonceTape = pool.map List.ofFn)
    (hReady : preparedPartsReady A n parts = true) (memo : Memo)
    (hMemo : ∀ nonce ∈ pool, ∀ g < cellCap (A.p.eval n)/4, ∀ r port,
      readLabel (n+1) (replayLookup (padAddress (List.ofFn nonce) g r port) memo) =
        F n key (padAddress (List.ofFn nonce) g r port)) :
    let p := A.p.eval n
    let ann := prepareAnnouncement A (encNat n,parts.announcement)
    let s := BeyondDS.decNat ann.2.1
    let ell := BeyondDS.decNat ann.2.2
    let word := (prepareReplayFromParts A fresh (encNat n) total parts).1
    let state := preparedReplayState word memo
    RealReplayContext F state.1.1 n p s ell parts.setupTape parts.keyTape parts.rowTape
      (decodeSlot (decBin parts.slotGuess)) (decBin parts.cellGuess) fresh pool key ∧
    (replayField word 14).length = p+1 ∧
    replayWorkClock n p ≤ state.1.2.1.length ∧
    state.1.2.2.length = p+1+(2*n+1)*(cellCap p/4) ∧
    state.2.1 = (false,false,numFrame 0 0 [] ann.1 (encNat n)) ∧
    state.2.2 = parts.localTape := by
  let p := A.p.eval n
  let g := cellCap p/4
  let block := p+1+(2*n+1)*g
  let ann := prepareAnnouncement A (encNat n,parts.announcement)
  let s := BeyondDS.decNat ann.2.1
  let ell := BeyondDS.decNat ann.2.2
  let w := (decBin parts.slotGuess)/2
  have hBase : 2*(p+g)+2 ≤ replayWorkClock n p := replay_scaledClock_ge n p
  have hTotal' : replayWorkClock n p ≤ total := hTotal
  have hBig := hBase.trans hTotal'
  have hp : p ≤ total := by omega
  have hfuel : p+1 ≤ total := by omega
  have hblock : block ≤ total := (replay_block_le_clock A n).trans hTotal
  have hWire : w ≤ total := by
    have hw := replay_decode_le parts.slotGuess
    rw [hsizes.slot] at hw
    change decBin parts.slotGuess < 2^(2*(p+g)).size at hw
    have hh := hw.trans_le (HILLBridge.two_pow_size_le (2*(p+g)))
    change decBin parts.slotGuess/2 ≤ total
    omega
  have hPos : 0<ell := by
    simp only [preparedPartsReady,Bool.and_eq_true,decide_eq_true_eq] at hReady
    exact hReady.1.2
  have hAnn : (∃ j ≤ p, ann.2.1 = encNat j) ∧ (∃ j ≤ p, ann.2.2 = encNat j) := by
    have hb := prepareAnnouncement_bounds A n parts.announcement
    dsimp only [ann,prepareAnnouncement] at hb ⊢
    rw [canonicalAnnouncement_exact] at hb ⊢
    obtain ⟨_,hs,he⟩ := hb
    have len (j : ℕ) : (encNat j).length = j+1 := by simp [encNat]
    simp only [len] at hs he
    exact ⟨⟨_,by omega,rfl⟩,⟨_,by omega,rfl⟩⟩
  obtain ⟨⟨s',hs',hAnnS⟩,⟨ell',he',hAnnE⟩⟩ := hAnn
  have hS : s=s' := by simp [s,hAnnS,BeyondDS.decNat_encNat_checked]
  have hE : ell=ell' := by simp [ell,hAnnE,BeyondDS.decNat_encNat_checked]
  have hClock : 64*(n+2)*(p+g+2)*(p+g+2)*(p+g+2) = replayWorkClock n p := by
    unfold replayWorkClock g
    ring
  dsimp only
  change RealReplayContext F _ n p s ell _ _ _ _ _ _ _ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  constructor
  · unfold preparedReplayState prepareReplayFromParts
    simp only [BeyondDS.decNat_encNat_checked,BeyondDS.untup_tup_checked,List.take_succ_cons,
      List.take_zero,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try simp only [replayField,BeyondDS.untup_tup_checked,List.getD_cons_succ,
      List.getD_cons_zero,decodeMemo_word,decodeSlot,List.length_replicate]
    · change encNat (min p total) = encNat p
      rw [min_eq_left hp]
    · change ann.2.1 = encNat s
      rw [hS]
      exact hAnnS
    · change ann.2.2 = encNat ell
      rw [hE]
      exact hAnnE
    · change encNat (min w total) = encNat w
      rw [min_eq_left hWire]
    · rw [hPool]
    · exact hMemo
    · change replayWorkClock n p ≤ min (64*(n+2)*(p+g+2)*(p+g+2)*(p+g+2)) total
      rw [hClock,min_eq_left hTotal']
    · exact hS.symm ▸ hs'
    · exact hE.symm ▸ he'
    · exact hPos
  · refine ⟨?_,?_,?_,?_,?_⟩
    all_goals try simp only [replayField,preparedReplayState,prepareReplayFromParts,
      BeyondDS.decNat_encNat_checked,BeyondDS.untup_tup_checked,List.getD_cons_succ,
      List.getD_cons_zero,List.length_replicate]
    · change min (p+1) total = p+1
      exact min_eq_left hfuel
    · change replayWorkClock n p ≤ min (64*(n+2)*(p+g+2)*(p+g+2)*(p+g+2)) total
      rw [hClock,min_eq_left hTotal']
    · exact min_eq_left hblock
    · rfl

end PPSLattice.GarbRows

end FILE_GarbNormalizedRealContext

section FILE_GarbRealMemoLookup

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- Reading a prepared address in the real-oracle transcript returns its exact
PRF response, even if the deterministic address list contains repetitions. -/
theorem replayRealMemo_lookup {n : ℕ} (F : PRFFunction n) (key : Label n) (qs : List Str)
    (q : Str) (hq : q ∈ qs) :
    replayLookup q (replayRealMemo F key qs) = List.ofFn (F key q) := by
  rw [replayLookup_exact,replayRealMemo,← List.map_reverse]
  have h : q ∈ qs.reverse := List.mem_reverse.mpr hq
  generalize qs.reverse = rev at h ⊢
  induction rev with
  | nil => simp at h
  | cons a as ih =>
    by_cases he : a=q
    · subst a
      simp
    · have ht : q ∈ as := (List.mem_cons.mp h).resolve_left (Ne.symm he)
      have hBeq : (q == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
      simpa only [List.map_cons,List.lookup_cons,hBeq,Bool.false_eq_true,if_false] using ih ht

theorem replayRealMemo_readLabel {n : ℕ} (F : PRFFunction n) (key : Label n) (qs : List Str)
    (q : Str) (hq : q ∈ qs) :
    readLabel (n+1) (replayLookup q (replayRealMemo F key qs)) = F key q := by
  rw [replayRealMemo_lookup F key qs q hq]
  simpa only [List.append_nil] using readLabel_ofFn_append (F key q) []

theorem replayRealMemo_indexed_lookup {n k g : ℕ} (F : PRFFunction n) (key : Label n)
    (clock : Str) (nonces : Fin k → Label n) (hCap : g ≤ clock.length) (i : PadIndex k g) :
    readLabel (n+1) (replayLookup (indexedAddress nonces i)
      (replayRealMemo F key (batchRequests clock (List.ofFn (fun j => List.ofFn (nonces j))) g))) =
      F key (indexedAddress nonces i) := by
  apply replayRealMemo_readLabel
  rw [batchRequests_indexed clock nonces hCap]
  exact List.mem_map.mpr ⟨i,mem_allPadIndices i,rfl⟩

end PPSLattice.GarbRows

end FILE_GarbRealMemoLookup

section FILE_GarbTypedSelectedLoop

set_option autoImplicit false
set_option maxHeartbeats 3300000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def oracleChallengeReply (F : PRFFamily) (n s ell : ℕ) (raw keys rows : Str)
    (slot : ℕ × Bool) (cut phaseCut : ℕ) (O : Str → Label (n+1))
    (nonce : Label n) (x : Str) (C : RestrictedDec.Circuit) : Option Str :=
  let gs := FixedTopology.compile ell s C
  selectedOracleWord (F n) (List.ofFn nonce) (fullKey n ell raw keys) x gs.1 gs.2 slot.1 slot.2 O
    cut phaseCut (readTables (n+1) gs.1.length rows)

noncomputable def replayVerdict (ph : ℕ) : PMF Bool :=
  if ph=2 then PMF.uniformOfFintype Bool else PMF.pure false

/-- Typed one-pass formulation of the same selective oracle interaction.
Every activation consumes one index in the original ordered nonce tape. -/
noncomputable def typedSelectedLoop (A : RestrictedDec.Adversary) (n s ell : ℕ)
    (inp : Str → Str) (aux : AuxiliaryPolicy n)
    (challenge : Label n → Str → RestrictedDec.Circuit → Option Str) (w : ℕ) (side : Bool) :
    List (Label n) → ℕ → Str → Str → Str → PMF Bool
  | [],ph,_,_,_ => replayVerdict ph
  | nonce::tail,ph,x,st,reply =>
    (A.activate n st reply).bind fun r =>
      match decGMove r.2 with
      | .query (some C) =>
        if circSize C ≤ s then
          (aux nonce C).bind (typedSelectedLoop A n s ell inp aux challenge w side tail ph x r.1)
        else typedSelectedLoop A n s ell inp aux challenge w side tail ph x r.1 []
      | .query none => typedSelectedLoop A n s ell inp aux challenge w side tail ph x r.1 []
      | .input y =>
        if ph=0 ∧ y.length=ell then
          if activeGuess y w side then PMF.pure false
          else typedSelectedLoop A n s ell inp aux challenge w side tail 1 y r.1 (inp y)
        else replayVerdict ph
      | .circ (some C) =>
        if ph=1 ∧ circSize C ≤ s then
          (challenge nonce x C).elim (PMF.pure false)
            (typedSelectedLoop A n s ell inp aux challenge w side tail 2 x r.1)
        else replayVerdict ph
      | .circ none => replayVerdict ph
      | .guess b => PMF.pure (decide (ph=2) && b)

theorem typedSelectedLoop_after (A : RestrictedDec.Adversary) (n s ell : ℕ)
    (inp : Str → Str) (aux : AuxiliaryPolicy n)
    (chal : Label n → Str → RestrictedDec.Circuit → Option Str) (w : ℕ) (side : Bool)
    (tape : List (Label n)) (x st ct : Str) :
    typedSelectedLoop A n s ell inp aux chal w side tape 2 x st ct =
      afterSelected A n s aux tape st ct := by
  induction tape generalizing st ct with
  | nil => simp [typedSelectedLoop,afterSelected,replayVerdict]
  | cons nonce tape ih =>
    simp only [typedSelectedLoop,afterSelected]
    congr 1
    funext r
    cases decGMove r.2 with
    | query C =>
      cases C with
      | none => exact ih _ _
      | some C =>
        by_cases hC : circSize C ≤ s
        · simp only [if_pos hC]
          apply congrArg (PMF.bind (aux nonce C))
          exact funext (ih r.1)
        · simp only [if_neg hC,ih]
    | input y => simp [replayVerdict]
    | circ C => cases C <;> simp [replayVerdict]
    | guess b => simp

theorem typedSelectedLoop_before (A : RestrictedDec.Adversary) (n s ell : ℕ)
    (inp : Str → Str) (aux : AuxiliaryPolicy n)
    (chal : Label n → Str → RestrictedDec.Circuit → Option Str) (w : ℕ) (side : Bool)
    (tape : List (Label n)) (ph : ℕ) (x st ct : Str) (hPh : ph ≤ 1) :
    typedSelectedLoop A n s ell inp aux chal w side tape ph x st ct =
    (beforeSelected A n s ell inp aux w side tape ph x st ct).bind (fun c =>
      c.elim (PMF.pure false) fun q =>
        (chal q.nonce q.input q.circuit).elim (PMF.pure false)
          (afterSelected A n s aux q.remaining q.state)) := by
  have h2 : ph ≠ 2 := by omega
  induction tape generalizing ph x st ct with
  | nil => simp [typedSelectedLoop,beforeSelected,replayVerdict,h2,PMF.pure_bind]
  | cons nonce tape ih =>
    simp only [typedSelectedLoop,beforeSelected,PMF.bind_bind]
    congr 1
    funext r
    cases decGMove r.2 with
    | query C =>
      cases C with
      | none => exact ih _ _ _ _ hPh h2
      | some C =>
        by_cases hC : circSize C ≤ s
        · simp only [if_pos hC,PMF.bind_bind]
          apply congrArg (PMF.bind (aux nonce C))
          exact funext (fun z => ih ph x r.1 z hPh h2)
        · simp only [if_neg hC,ih _ _ _ _ hPh h2]
    | input y =>
      by_cases hI : ph=0 ∧ y.length=ell
      · by_cases hSide : activeGuess y w side
        · simp [hI.1,hI.2,hSide,PMF.pure_bind]
        · simp [hI.1,hI.2,hSide,ih 1 y r.1 (inp y) (by decide) (by decide)]
      · have hI' : ¬(ph=0 ∧ y.length=ell ∧ ¬activeGuess y w side) := fun h => hI ⟨h.1,h.2.1⟩
        simp only [if_neg hI,if_neg hI',PMF.pure_bind,Option.elim_none,replayVerdict,if_neg h2]
    | circ C =>
      cases C with
      | none => simp only [replayVerdict,if_neg h2,PMF.pure_bind,Option.elim_none]
      | some C =>
        by_cases hC : ph=1 ∧ circSize C ≤ s
        · simp only [if_pos hC,PMF.pure_bind,Option.elim_some]
          cases hv : chal nonce x C with
          | none => rfl
          | some v => exact typedSelectedLoop_after A n s ell inp aux chal w side tape x r.1 v
        · simp only [if_neg hC,replayVerdict,if_neg h2,PMF.pure_bind,Option.elim_none]
    | guess b => simp only [h2,decide_false,Bool.false_and,PMF.pure_bind,Option.elim_none]

theorem typedSelectedLoop_oracle (F : PRFFamily) (A : RestrictedDec.Adversary) (n s ell : ℕ)
    (raw keys rows : Str) (slot : ℕ × Bool) (cut phaseCut : ℕ) (O : Str → Label (n+1))
    (tape : List (Label n)) (st : Str) :
    typedSelectedLoop A n s ell (inputBits n s ell raw) (auxiliaryReplayLaw F n s ell raw slot.1 slot.2 O)
      (oracleChallengeReply F n s ell raw keys rows slot cut phaseCut O) slot.1 slot.2 tape 0 [] st (encNat n) =
    selectedBankOracle F A n s ell raw keys rows slot cut phaseCut O tape st := by
  rw [typedSelectedLoop_before _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)]
  rfl

end PPSLattice.GarbRows

end FILE_GarbTypedSelectedLoop

section FILE_GarbNativeRealReplies

set_option autoImplicit false
set_option maxHeartbeats 14000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

private theorem realReplay_planData {F : PRFFamily} {ctx : Str} {n p s ell : ℕ}
    {raw keys rows : Str} {slot : ℕ × Bool} {cut : ℕ} {fresh : Bool}
    {pool : List (Label n)} {key : Label n}
    (h : RealReplayContext F ctx n p s ell raw keys rows slot cut fresh pool key)
    (r : ReplyRequest) (hCtx : r.1=ctx) (C : RestrictedDec.Circuit)
    (hC : RestrictedDec.decCircuit r.2.2.2=some C) (hOut : C.outs.length ≤ p) :
    ((requestPlan r).1.map FixedTopology.interpret,(requestPlan r).2)=FixedTopology.compile ell s C ∧
      (requestPlan r).1.length ≤ (replayField ctx 13).length ∧
      (FixedTopology.compile ell s C).1.length ≤ cellCap p/4 := by
  obtain ⟨he,hs,hg⟩ := realReplay_clock_counts h
  have hPlan := requestPlan_exact r C hC (by simpa only [hCtx,h.width,BeyondDS.decNat_encNat_checked] using he)
    (by simpa only [hCtx,h.size,BeyondDS.decNat_encNat_checked] using hs)
  simp only [hCtx,h.width,h.size,BeyondDS.decNat_encNat_checked] at hPlan
  have hLen : (requestPlan r).1.length=(FixedTopology.compile ell s C).1.length := by
    simpa only [List.length_map] using congrArg (fun x => x.1.length) hPlan
  have hCap := compile_cells_le s ell p C h.size_le h.width_le hOut
  have hG : (FixedTopology.compile ell s C).1.length ≤ cellCap p/4 := by omega
  exact ⟨hPlan,(hLen ▸ hG).trans hg,hG⟩

theorem renderOracleCircuit_congr_addresses {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (slot : ℕ × Bool) (cut : ℕ) (rows : List (Table (n+1)))
    (O P : Str → Label (n+1)) (h : ∀ g < gs.length, ∀ r port,
      O (padAddress nonce g r port)=P (padAddress nonce g r port)) :
    renderOracleCircuit F nonce K x gs outs slot.1 slot.2 O cut rows =
      renderOracleCircuit F nonce K x gs outs slot.1 slot.2 P cut rows := by
  simp only [renderOracleCircuit]
  apply congrArg (fun (cells : List (Table (n+1))) =>
    nonce ++ cells.flatMap tableWord ++ realOutputMasks K outs)
  apply congrArg List.ofFn
  funext i
  exact oracleHybridTable_congr_addresses F nonce K x gs slot.1 slot.2 O P cut i _ (h i i.isLt)

theorem renderOracleCircuit_zero_rows {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate) (outs : List ℕ) (slot : ℕ × Bool)
    (O : Str → Label (n+1)) (rows other : List (Table (n+1))) :
    renderOracleCircuit F nonce K x gs outs slot.1 slot.2 O 0 rows =
      renderOracleCircuit F nonce K x gs outs slot.1 slot.2 O 0 other := by
  simp only [renderOracleCircuit]
  apply congrArg (fun (cells : List (Table (n+1))) =>
    nonce ++ cells.flatMap tableWord ++ realOutputMasks K outs)
  apply congrArg List.ofFn
  funext i
  funext r
  simp only [oracleHybridTable,Nat.not_lt_zero,false_and,if_false]

def auxiliaryWord (F : PRFFamily) (n s ell : ℕ) (raw keys : Str)
    (slot : ℕ × Bool) (O : Str → Label (n+1)) (nonce : Label n) (C : RestrictedDec.Circuit) : Str :=
  let plan := FixedTopology.compile ell s C
  let chosen := if slot.1<ell then slot.1 else ell+plan.1.length
  renderOracleCircuit (F n) (List.ofFn nonce) (fullKey n ell raw keys)
    (List.replicate ell false) plan.1 plan.2 chosen slot.2 O 0 []

theorem auxiliaryWord_take (F : PRFFamily) (n s ell : ℕ) (raw keys : Str)
    (slot : ℕ × Bool) (O : Str → Label (n+1)) (nonce : Label n) (C : RestrictedDec.Circuit)
    (he : 0<ell) :
    auxiliaryWord F n s ell raw (keys.take ((2*n+1)*(FixedTopology.compile ell s C).1.length))
      slot O nonce C = auxiliaryWord F n s ell raw keys slot O nonce C := by
  unfold auxiliaryWord
  dsimp only
  obtain ⟨hs,ho⟩ := FixedTopology.compile_wellScoped ell s C he
  apply renderOracleCircuit_key_congr
  · simpa only [List.length_replicate] using hs
  · simpa only [List.length_replicate] using ho
  · intro j hj
    simp only [List.length_replicate] at hj
    by_cases hJ : j<ell
    · simp only [fullKey,if_pos hJ]
    · simp only [fullKey,if_neg hJ]
      exact rawKey_take_prefix n _ _ keys (by omega)

theorem auxWord_law (F : PRFFamily) (n s ell g : ℕ) (raw : Str)
    (slot : ℕ × Bool) (O : Str → Label (n+1)) (nonce : Label n) (C : RestrictedDec.Circuit)
    (he : 0<ell) (hG : (FixedTopology.compile ell s C).1.length ≤ g) :
    (AvgPHETH.uniformDist ((2*n+1)*g)).map (fun keys => auxiliaryWord F n s ell raw keys slot O nonce C) =
      auxiliaryReplayLaw F n s ell raw slot.1 slot.2 O nonce C := by
  simp only [auxiliaryReplayLaw]
  rw [← HILLBridge.uniformDist_take (Nat.mul_le_mul_left (2*n+1) hG),PMF.map_comp]
  congr 1
  funext keys
  exact (auxiliaryWord_take F n s ell raw keys slot O nonce C he).symm

theorem replayInput_real {F : PRFFamily} {ctx : Str} {n p s ell : ℕ}
    {raw keys rows : Str} {slot : ℕ × Bool} {cut : ℕ} {fresh : Bool}
    {pool : List (Label n)} {key : Label n}
    (h : RealReplayContext F ctx n p s ell raw keys rows slot cut fresh pool key)
    (fr coins body : Str) :
    (actualReplies (prfWord F)).input (ctx,fr,coins,body)=inputBits n s ell raw body :=
  requestInputWord_exact _ _ _ _ _ h.security h.size h.width h.setup

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

open UniformPRF

theorem replayAux_real {F : PRFFamily} {ctx : Str} {n p s ell : ℕ}
    {raw keys rows : Str} {slot : ℕ × Bool} {cut : ℕ} {fresh : Bool}
    {pool : List (Label n)} {key : Label n}
    (h : RealReplayContext F ctx n p s ell raw keys rows slot cut fresh pool key)
    (ph i : ℕ) (x st ct coins body : Str) (nonce : Label n) (C : RestrictedDec.Circuit)
    (hNonce : pool[i]?=some nonce) (hMem : nonce ∈ pool)
    (hC : RestrictedDec.decCircuit body=some C) (hO : C.outs.length ≤ p) :
    (actualReplies (prfWord F)).aux (ctx,numFrame ph i x st ct,coins,body) =
      auxiliaryWord F n s ell raw (coins.drop (p+1)) slot (F n key) nonce C := by
  let q : ReplyRequest := (ctx,numFrame ph i x st ct,coins,body)
  let plan := FixedTopology.compile ell s C
  obtain ⟨hp,hc,hg⟩ := realReplay_planData h q rfl C hC hO
  obtain ⟨he,hs,_⟩ := realReplay_clock_counts h
  have he' : BeyondDS.decNat (replayField q.1 3) ≤ (replayField q.1 13).length := by
    simpa only [q,h.width,BeyondDS.decNat_encNat_checked] using he
  have hs' : BeyondDS.decNat (replayField q.1 2) ≤ (replayField q.1 13).length := by
    simpa only [q,h.size,BeyondDS.decNat_encNat_checked] using hs
  have hx : (List.replicate ell false).length=BeyondDS.decNat (replayField q.1 3) := by
    simp only [q,List.length_replicate,h.width,BeyondDS.decNat_encNat_checked]
  have hX : List.replicate ell false =
      (if false then replayField q.2.1 2 else
        boundedReplicate (replayField q.1 13) (BeyondDS.decNat (replayField q.1 3)) false) := by
    simp only [Bool.false_eq_true,if_false,← hx,List.length_replicate]
    exact (boundedReplicate_of_le _ _ _ he).symm
  have hr := renderRequest_exact F q false (List.replicate ell false) C hC he' hs' hc hx
    (by simpa only [List.length_replicate] using h.width_pos) hX
  have hn := requestNonce_nth ctx pool h.nonces ph i x st ct coins body nonce hNonce
  have hLen : (requestPlan q).1.length=plan.1.length := by
    simpa only [List.length_map] using congrArg (fun x => x.1.length) hp
  change renderRequest (prfWord F) q false = auxiliaryWord F n s ell raw _
    slot (F n key) nonce C
  simp only [requestJob,requestOracle,requestBase,Bool.false_eq_true,if_false,Bool.false_or,
    h.security,h.budget,h.width,h.size,h.setup,h.wire,h.side,h.replacement,
    List.head?_cons,Option.getD_some,BeyondDS.decNat_encNat_checked,decide_eq_true_eq,
    q,hn] at hr
  have hnField : BeyondDS.decNat (replayField ctx 0)=n := by simp only [h.security,BeyondDS.decNat_encNat_checked]
  rw [hnField] at hr
  rw [hr]
  simp only [auxiliaryWord,show (requestPlan (ctx,numFrame ph i x st ct,coins,body)).1.length=plan.1.length from hLen]
  rw [renderOracleCircuit_zero_rows (F n) _ _ _ _ _
    (if slot.1<ell then slot.1 else ell+plan.1.length,slot.2) _ _ []]
  apply renderOracleCircuit_congr_addresses
  intro j hj r port
  exact h.memo nonce hMem j (hj.trans_le hg) r port

theorem replayChallenge_real {F : PRFFamily} {ctx : Str} {n p s ell : ℕ}
    {raw keys rows : Str} {slot : ℕ × Bool} {cut : ℕ} {fresh : Bool}
    {pool : List (Label n)} {key : Label n}
    (h : RealReplayContext F ctx n p s ell raw keys rows slot cut fresh pool key)
    (ph i : ℕ) (x st ct coins body : Str) (nonce : Label n) (C : RestrictedDec.Circuit)
    (hNonce : pool[i]?=some nonce) (hMem : nonce ∈ pool)
    (hC : RestrictedDec.decCircuit body=some C) (hO : C.outs.length ≤ p) (hX : x.length=ell) :
    (actualReplies (prfWord F)).challenge (ctx,numFrame ph i x st ct,coins,body) =
      (oracleChallengeReply F n s ell raw keys rows slot cut (cut+fresh.toNat) (F n key) nonce x C).elim
        (false,[]) (fun w => (true,w)) := by
  let q : ReplyRequest := (ctx,numFrame ph i x st ct,coins,body)
  let plan := FixedTopology.compile ell s C
  obtain ⟨hp,hc,hg⟩ := realReplay_planData h q rfl C hC hO
  obtain ⟨he,hs,_⟩ := realReplay_clock_counts h
  have he' : BeyondDS.decNat (replayField q.1 3) ≤ (replayField q.1 13).length := by
    simpa only [q,h.width,BeyondDS.decNat_encNat_checked] using he
  have hs' : BeyondDS.decNat (replayField q.1 2) ≤ (replayField q.1 13).length := by
    simpa only [q,h.size,BeyondDS.decNat_encNat_checked] using hs
  have hx : x.length=BeyondDS.decNat (replayField q.1 3) := by
    simpa only [q,h.width,BeyondDS.decNat_encNat_checked] using hX
  have hX' : x = (if true then replayField q.2.1 2 else
      boundedReplicate (replayField q.1 13) (BeyondDS.decNat (replayField q.1 3)) false) := by
    simp only [if_true,q,numFrame_input]
  have hScope : FixedTopology.WellScoped (replayField q.2.1 2).length
      ((requestPlan q).1.map FixedTopology.interpret) := by
    have hPlan := congrArg Prod.fst hp
    change (requestPlan q).1.map FixedTopology.interpret=plan.1 at hPlan
    rw [hPlan]
    simpa only [q,numFrame_input,hX] using (FixedTopology.compile_wellScoped ell s C h.width_pos).1
  have ht := checkTarget_exact q hScope
  simp only [requestBase,requestOracle,requestCut,Bool.true_or,if_true,
    q,h.security,h.wire,h.side,h.width,h.setup,h.internal,h.cell,
    List.head?_cons,Option.getD_some,BeyondDS.decNat_encNat_checked,numFrame_input,
    show (requestPlan (ctx,numFrame ph i x st ct,coins,body)).1.map FixedTopology.interpret=plan.1 from congrArg Prod.fst hp] at ht
  have hnField : BeyondDS.decNat (replayField ctx 0)=n := by simp only [h.security,BeyondDS.decNat_encNat_checked]
  rw [hnField] at ht
  have hGuard : checkTarget q=decide (electedKey (fullKey n ell raw keys) x plan.1 cut=some (slot.1,slot.2)) := ht
  change (actualReplies (prfWord F)).challenge q = _
  simp only [actualReplies,oracleChallengeReply,selectedOracleWord]
  rw [hGuard]
  dsimp only [plan]
  by_cases hit : electedKey (fullKey n ell raw keys) x (FixedTopology.compile ell s C).1 cut=some (slot.1,slot.2)
  · simp only [hit,decide_true,if_true,Option.elim_some]
    apply congrArg (fun w => (true,w))
    have hr := renderRequest_exact F q true x C hC he' hs' hc hx (hX ▸ h.width_pos) hX'
    have hn := requestNonce_nth ctx pool h.nonces ph i x st ct coins body nonce hNonce
    have hFresh : (if fresh then cut+1 else cut)=cut+fresh.toNat := by cases fresh <;> rfl
    simp only [requestJob,requestOracle,requestBase,requestCut,Bool.true_or,if_true,
      q,h.security,h.width,h.size,h.setup,h.internal,h.wire,h.side,h.replacement,h.switch,h.cell,
      List.head?_cons,Option.getD_some,BeyondDS.decNat_encNat_checked,hn,hFresh] at hr
    rw [hnField] at hr
    rw [hr]
    apply renderOracleCircuit_congr_addresses
    intro j hj r port
    exact h.memo nonce hMem j (hj.trans_le hg) r port
  · simp only [hit,decide_false,Bool.false_eq_true,if_false,Option.elim_none]

end PPSLattice.GarbRows

end FILE_GarbNativeRealReplies

section FILE_GarbReplayTerminalPayload

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- The controller always clears the framed payload when it records a verdict. -/
theorem localReplayStep_terminal_empty (machine : Str → Str) (R : ReplayReplies)
    (ctx frame coins : Str)
    (hTop : (localReplayStep machine R (ctx,frame,coins)).1 = true) :
    (localReplayStep machine R (ctx,frame,coins)).2.2 = [] := by
  let Clears (out : ReactiveTape.Frame) := out.1 = true → out.2.2 = []
  suffices Clears (localReplayStep machine R (ctx,frame,coins)) from this hTop
  have stops (b : Bool) : Clears (true,b,[]) := fun _ => rfl
  have continues (w : Str) : Clears (false,false,w) := by intro h; contradiction
  unfold localReplayStep
  dsimp only
  split
  · exact stops _
  split
  · exact continues _
  split
  · split
    · split
      · exact stops _
      · exact continues _
    · exact stops _
  split
  · split
    · split
      · exact continues _
      · exact stops _
    · exact stops _
  split <;> exact stops _

end PPSLattice.GarbRows

end FILE_GarbReplayTerminalPayload

section FILE_GarbReplayFairRun

set_option autoImplicit false
set_option maxHeartbeats 1850000
open QAlgorithms.Complexity

namespace PPSLattice.ReactiveTape

/-- Advance with a supplied full activation block. This is the exact frame
projection of the native step, including its truncation. -/
def nextFrame (f : Step) (cfg : Config) (fr : Frame) (coins : Str) : Frame :=
  let out := if fr.1 then fr else f (cfg.1,fr.2.2,coins)
  (out.1,out.2.1,out.2.2.take cfg.2.1.length)

theorem step_full_block (f : Step) (cfg : Config) (fr : Frame) (head tail : Str) (b : Bool)
    (h : head.length = cfg.2.2.length) :
    step f ((cfg,fr,head++tail),b) = (cfg,nextFrame f cfg fr head,tail) := by
  unfold step nextFrame
  dsimp only
  rw [List.take_left' h,List.drop_left' h]

/-- Run the exact clipped native controller with independent fixed-width
activation blocks. The final unhandled value is false on an exhausted tape. -/
noncomputable def runFairBlocks (f : Step) (cfg : Config) : ℕ → Frame → PMF Bool
  | 0, fr => PMF.pure (if fr.1 then fr.2.1 else false)
  | k+1, fr => (AvgPHETH.uniformDist cfg.2.2.length).bind fun coins =>
      runFairBlocks f cfg k (nextFrame f cfg fr coins)

private theorem run_fair_bind_support {α β : Type} (d : PMF α) (f g : α → PMF β)
    (h : ∀ x ∈ d.support, f x = g x) : d.bind f = d.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ d.support
  · rw [h x hx]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]

/-- With the exact total tape length, the original deterministic tape runner
has exactly the law of an independent draw at every activation. -/
theorem run_uniform_tape (f : Step) (cfg : Config) (fr : Frame) (fuel : Str) :
    (AvgPHETH.uniformDist (fuel.length*cfg.2.2.length)).map
      (fun raw => run f (fuel,(cfg,fr,raw))) = runFairBlocks f cfg fuel.length fr := by
  induction fuel generalizing fr with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,uniformDist_zero,PMF.pure_map]
    rfl
  | cons b fuel ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm,← uniformDist_append,PMF.map_bind]
    change _ = (AvgPHETH.uniformDist cfg.2.2.length).bind _
    apply run_fair_bind_support
    intro head hh
    simp only [PMF.map_comp,Function.comp_def]
    have hs : ∀ tail : Str, run f (b::fuel,(cfg,fr,head++tail)) =
        run f (fuel,(cfg,nextFrame f cfg fr head,tail)) := by
      intro tail
      change run f (fuel,step f ((cfg,fr,head++tail),b)) = _
      rw [step_full_block f cfg fr head tail b (uniformDist_support_length _ hh)]
    simp only [hs]
    exact ih _

/-- Terminal native states retain the recorded verdict for every subsequent
block, even though the tape and the inert raw frame may still be trimmed. -/
theorem runFairBlocks_terminal (f : Step) (cfg : Config) (k : ℕ) (fr : Frame) (h : fr.1 = true) :
    runFairBlocks f cfg k fr = PMF.pure fr.2.1 := by
  induction k generalizing fr with
  | zero => simp [runFairBlocks,h]
  | succ k ih =>
    simp only [runFairBlocks]
    have hx (coins : Str) : nextFrame f cfg fr coins = (true,fr.2.1,fr.2.2.take cfg.2.1.length) := by
      simp [nextFrame,h]
    simp_rw [hx,ih (true,fr.2.1,fr.2.2.take cfg.2.1.length) rfl]
    exact PMF.bind_const _ _

end PPSLattice.ReactiveTape

end FILE_GarbReplayFairRun

section FILE_GarbNativeRealLoop

set_option autoImplicit false
set_option maxHeartbeats 7000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open ReactiveTape

private theorem decGMove_query_body {word : Str} {C : RestrictedDec.Circuit}
    (h : decGMove word=.query (some C)) : RestrictedDec.decCircuit (replayField word 1)=some C := by
  unfold decGMove at h
  dsimp only at h
  split at h <;> first | exact GMove.query.inj h | contradiction

private theorem decGMove_circ_body {word : Str} {C : RestrictedDec.Circuit}
    (h : decGMove word=.circ (some C)) : RestrictedDec.decCircuit (replayField word 1)=some C := by
  unfold decGMove at h
  dsimp only at h
  split at h <;> first | exact GMove.circ.inj h | contradiction

private theorem decGMove_input_body {word y : Str}
    (h : decGMove word=.input y) : replayField word 1=y := by
  unfold decGMove at h
  dsimp only at h
  split at h <;> first | exact GMove.input.inj h | contradiction

private theorem bind_round_blocks {β : Type} (p d : ℕ) (f : Str → PMF β) :
    (AvgPHETH.uniformDist (p+1+d)).bind f =
      (AvgPHETH.uniformDist p).bind fun a =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (AvgPHETH.uniformDist d).bind fun z => f (a++b::z) := by
  rw [show p+1+d=p+(d+1) by omega,← uniformDist_append]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
  congr 1
  funext a
  rw [uniformDist_succ]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]

private theorem replayRoundOutput_append (machine : Str → Str) (nField st ct a : Str)
    (p : ℕ) (b : Bool) (z : Str) (ha : a.length=p) :
    runtimeRoundOutput machine nField st ct p (a++b::z) =
      runtimeRoundOutput machine nField st ct p a := by
  dsimp only [runtimeRoundOutput]
  rw [List.take_left' ha,List.take_of_length_le ha.le]

private theorem localNumFrame_shape (p ph i : ℕ) (x st ct : Str)
    (hPh : ph ≤ 2) (hX : x.length ≤ p) :
    ReplayFrameShape p (numFrame ph i x st ct) := by
  refine ⟨?_,⟨i,numFrame_index _ _ _ _ _⟩,by simpa only [numFrame_input] using hX⟩
  rw [numFrame_phase]
  simpa [encNat] using (show ph+1 ≤ 3 by omega)

private theorem nextFrame_exact_real (F : PRFFamily) (machine : Str → Str) (cfg : Config)
    {n p : ℕ} (hPub : ReplayPublicSizes cfg.1 n p)
    (hClock : replayWorkClock n p ≤ cfg.2.1.length)
    (ph i : ℕ) (x st ct coins : Str) (hPh : ph ≤ 2) (hX : x.length ≤ p) :
    nextFrame (localReplayStep machine (actualReplies (prfWord F))) cfg
        (false,false,numFrame ph i x st ct) coins =
      localReplayStep machine (actualReplies (prfWord F)) (cfg.1,numFrame ph i x st ct,coins) := by
  simp only [nextFrame,Bool.false_eq_true,if_false]
  let a := localReplayStep machine (actualReplies (prfWord F)) (cfg.1,numFrame ph i x st ct,coins)
  change (a.1,a.2.1,a.2.2.take cfg.2.1.length)=a
  by_cases hOut : a.1=false
  · have hf := (localReplayStep_fits machine (prfWord F) hPub
        (localNumFrame_shape p ph i x st ct hPh hX) hOut).1
    rw [List.take_of_length_le (hf.trans hClock)]
  · have hTop : a.1=true := by cases ha : a.1 <;> simp_all
    have ht := localReplayStep_terminal_empty machine (actualReplies (prfWord F))
      cfg.1 (numFrame ph i x st ct) coins hTop
    change a.2.2=[] at ht
    rw [ht]
    simpa only [List.take_nil] using (Prod.ext rfl (Prod.ext rfl ht.symm) : (a.1,a.2.1,[]) = a)

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

open ReactiveTape

/-- Exact native recursive replay, including the one extra terminal activation
that supplies a fair fallback when the original adversary exhausted its tape. -/
theorem nativeRealLoop (F : PRFFamily) (A : RestrictedDec.Adversary) (cfg : Config)
    (n s ell : ℕ) (raw keys rows : Str) (slot : ℕ × Bool) (cut : ℕ) (fresh : Bool)
    (pool : List (Label n)) (key : Label n)
    (hCtx : RealReplayContext F cfg.1 n (A.p.eval n) s ell raw keys rows slot cut fresh pool key)
    (hClock : replayWorkClock n (A.p.eval n) ≤ cfg.2.1.length)
    (hBlock : cfg.2.2.length = A.p.eval n+1+(2*n+1)*(cellCap (A.p.eval n)/4))
    (hLen : pool.length=A.p.eval n)
    (tape : List (Label n)) (i ph : ℕ) (x st ct : Str)
    (hTake : pool.drop i=tape) (hi : i ≤ A.p.eval n) (hPh : ph ≤ 2)
    (hX : x.length ≤ A.p.eval n) (hV : ph=1 → x.length=ell) :
    runFairBlocks (localReplayStep A.f (actualReplies (prfWord F))) cfg (tape.length+1)
      (false,false,numFrame ph i x st ct) =
    typedSelectedLoop A n s ell (inputBits n s ell raw)
      (auxiliaryReplayLaw F n s ell raw slot.1 slot.2 (F n key))
      (oracleChallengeReply F n s ell raw keys rows slot cut (cut+fresh.toNat) (F n key))
      slot.1 slot.2 tape ph x st ct := by
  let p := A.p.eval n
  let G := cellCap p/4
  let d := (2*n+1)*G
  let R := actualReplies (prfWord F)
  let f := localReplayStep A.f R
  have hPub := realReplayContext_public hCtx
  have hTerminal (k : ℕ) (hit b : Bool) :
      runFairBlocks (localReplayStep A.f (actualReplies (prfWord F))) cfg k
        (localTerminal hit b)=PMF.pure (hit && b) :=
    runFairBlocks_terminal f cfg k _ rfl
  have hStep (ph i : ℕ) (x st ct coins : Str) (hPh : ph ≤ 2) (hX : x.length ≤ p) :
      nextFrame f cfg (false,false,numFrame ph i x st ct) coins =
        localReplayStep A.f R (cfg.1,numFrame ph i x st ct,coins) :=
    nextFrame_exact_real F A.f cfg hPub hClock ph i x st ct coins hPh hX
  have hSupport (coins : Str) (ha : coins ∈ (AvgPHETH.uniformDist p).support) : coins.length=p :=
    uniformDist_support_length p ha
  induction tape generalizing i ph x st ct with
  | nil =>
    have ht := congrArg List.length hTake
    simp only [List.length_drop,List.length_nil,hLen] at ht
    have hAt : i=p := by dsimp only [p] at *; omega
    simp only [List.length_nil,Nat.zero_add,runFairBlocks,hBlock,typedSelectedLoop]
    change (AvgPHETH.uniformDist (p+1+d)).bind _ = _
    rw [bind_round_blocks]
    conv_rhs => rw [← PMF.bind_const (AvgPHETH.uniformDist p) (replayVerdict ph)]
    apply bind_congr_support
    intro act ha
    have haL := hSupport act ha
    have hFall (b : Bool) (z : Str) : ((act++b::z).drop p).head?.getD false=b := by
      rw [List.drop_left' haL]
      rfl
    have hNative (coins : Str) := hStep ph i x st ct coins hPh hX
    dsimp only [f,R] at hNative
    have hDone (b : Bool) (z : Str) :
        localReplayStep A.f (actualReplies (prfWord F))
          (cfg.1,numFrame ph i x st ct,act++b::z)=localTerminal (decide (ph=2)) b := by
      rw [localReplayStep_semantic A.f _ cfg.1 n p s ell slot.1 slot.2 ph i x st ct _
        hCtx.security hCtx.budget hCtx.size hCtx.width hCtx.wire hCtx.side]
      simp only [hAt,le_rfl,if_true,hFall]
    simp only [hNative,hDone,localTerminal,if_true,PMF.bind_const]

    unfold replayVerdict
    by_cases hP : ph=2
    · simp [hP,show (fun b : Bool => PMF.pure b)=PMF.pure from rfl,PMF.bind_pure]
    · simp [hP,PMF.bind_const]
  | cons nonce tape ih =>
    have hTotal := congrArg List.length hTake
    simp only [List.length_drop,List.length_cons,hLen] at hTotal
    have hLt : i<p := by dsimp only [p] at *; omega
    have hDrop : pool.drop (i+1)=tape := by
      have hd := congrArg (List.drop 1) hTake
      simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using hd
    have hN : pool[i]?=some nonce := by
      have hn := congrArg (fun ns : List (Label n) => ns[0]?) hTake
      simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] using hn
    have hMem : nonce ∈ pool := List.mem_of_getElem? hN
    rw [show (nonce::tape).length+1=tape.length+1+1 by simp]
    rw [runFairBlocks,hBlock,typedSelectedLoop]
    change (AvgPHETH.uniformDist (p+1+d)).bind _ = _
    rw [bind_round_blocks,← replayActivateWord_law,PMF.bind_map]
    apply bind_congr_support
    intro act ha
    have haL := hSupport act ha
    let out := replayActivateWord A n st ct act
    let body := replayField out.2 1
    have hFall (b : Bool) (z : Str) : ((act++b::z).drop p).head?.getD false=b := by
      rw [List.drop_left' haL]
      rfl
    have hKeys (b : Bool) (z : Str) : (act++b::z).drop (p+1)=z := by
      rw [← List.drop_drop,List.drop_left' haL]
      rfl
    have hOut (b : Bool) (z : Str) : runtimeRoundOutput A.f (encNat n) st ct p (act++b::z)=out :=
      replayRoundOutput_append A.f (encNat n) st ct act p b z haL
    have hBound : out.2.length ≤ p := by unfold out replayActivateWord; exact List.length_take_le _ _
    have hBody : body.length ≤ p := (replayField_length_bound _ _).trans hBound
    have hNative (coins : Str) := hStep ph i x st ct coins hPh hX
    dsimp only [f,R] at hNative
    simp only [Function.comp_def,hNative]
    have hLocal (coins : Str) := localReplayStep_semantic A.f R cfg.1 n p s ell slot.1 slot.2
      ph i x st ct coins hCtx.security hCtx.budget hCtx.size hCtx.width hCtx.wire hCtx.side
    dsimp only [R] at hLocal
    have haTake (b : Bool) (z : Str) : (act++b::z).take p=act.take p := by
      rw [List.take_left' haL,List.take_of_length_le haL.le]
    have haState : (replayField (A.f (BeyondDS.tup [encNat n,st,ct,act.take p])) 0).take p=out.1 := rfl
    have haMove : (replayField (A.f (BeyondDS.tup [encNat n,st,ct,act.take p])) 1).take p=out.2 := rfl
    simp only [hLocal,if_neg (Nat.not_le_of_gt hLt),hOut,hFall,haTake,haState,haMove]

    have hGo (ph' : ℕ) (x' ct' : Str) (hPh' : ph' ≤ 2) (hX' : x'.length ≤ p)
        (hV' : ph'=1 → x'.length=ell) :=
      ih (i+1) ph' x' out.1 ct' hDrop (Nat.succ_le_of_lt hLt) hPh' hX' hV'
    have hFallback :
        ((PMF.uniformOfFintype Bool).bind fun b => PMF.pure (decide (ph=2) && b)) = replayVerdict ph := by
      unfold replayVerdict
      by_cases hp : ph=2 <;> simp [hp,PMF.bind_const]
    cases hm : decGMove out.2 with
    | query cc =>
      cases cc with
      | none =>
        simp only [localNext,hGo ph x [] hPh hX hV,PMF.bind_const]
        rfl
      | some C =>
        by_cases hC : circSize C ≤ s
        · have hCode := decGMove_query_body hm
          have hO := (decoded_circuit_outputs_le body C hCode).trans hBody
          have hAux (b : Bool) (z : Str) :
              R.aux (cfg.1,numFrame ph i x st ct,act++b::z,body) =
              auxiliaryWord F n s ell raw z slot (F n key) nonce C := by
            rw [replayAux_real hCtx ph i x st ct _ body nonce C hN hMem hCode hO,hKeys]
          dsimp only [R,body] at hAux
          simp only [if_pos hC,hAux,localNext]
          simp_rw [hGo ph x _ hPh hX hV]
          rw [PMF.bind_const]
          have hGate := compile_cells_le s ell p C hCtx.size_le hCtx.width_le hO
          have hg : (FixedTopology.compile ell s C).1.length ≤ G := by dsimp only [G]; omega
          rw [← auxWord_law F n s ell G raw slot (F n key) nonce C hCtx.width_pos hg,PMF.bind_map]
          rfl
        · simp only [if_neg hC,localNext,hGo ph x [] hPh hX hV,PMF.bind_const]
          rfl
    | input y =>
      by_cases hI : ph=0 ∧ y.length=ell
      · have hBody' : body=y := decGMove_input_body hm
        have hSide : (slot.1<ell ∧ y.getD slot.1 false=slot.2) ↔ activeGuess y slot.1 slot.2 := by
          simp only [activeGuess,hI.2]
        by_cases hG : activeGuess y slot.1 slot.2
        · simp only [if_pos hI,if_pos (hSide.mpr hG),if_pos hG,hTerminal,Bool.false_and,PMF.bind_const]
        · have hInput (b : Bool) (z : Str) :
              R.input (cfg.1,numFrame ph i x st ct,act++b::z,body)=inputBits n s ell raw y := by
            rw [replayInput_real hCtx,hBody']
          dsimp only [R,body] at hInput
          have hY : y.length ≤ p := hI.2.trans_le hCtx.width_le
          simp only [if_pos hI,if_neg (mt hSide.mp hG),if_neg hG,hInput,localNext,
            hGo 1 y (inputBits n s ell raw y) (by decide) hY (fun _ => hI.2),PMF.bind_const]
          rfl
      · simp only [if_neg hI,hTerminal,PMF.bind_const,hFallback]
    | circ cc =>
      cases cc with
      | none =>
        simp only [hTerminal,PMF.bind_const,hFallback]
      | some C =>
        by_cases hC : ph=1 ∧ circSize C ≤ s
        · have hCode := decGMove_circ_body hm
          have hO := (decoded_circuit_outputs_le body C hCode).trans hBody
          let reply := oracleChallengeReply F n s ell raw keys rows slot cut (cut+fresh.toNat)
            (F n key) nonce x C
          have hCh (b : Bool) (z : Str) :
              R.challenge (cfg.1,numFrame ph i x st ct,act++b::z,body) =
                reply.elim (false,[]) (fun word => (true,word)) :=
            replayChallenge_real hCtx ph i x st ct _ body nonce C hN hMem hCode hO (hV hC.1)
          dsimp only [R,body] at hCh
          simp only [if_pos hC,hCh]
          cases hReply : reply with
          | none =>
            dsimp only [reply] at hReply
            simp only [hReply,Option.elim_none,Bool.false_eq_true,if_false,hTerminal,Bool.false_and,
              PMF.bind_const]
          | some word =>
            dsimp only [reply] at hReply
            simp only [hReply,Option.elim_some,if_true,localNext,
              hGo 2 x word (by decide) hX (by simp),PMF.bind_const]
            rfl
        · simp only [if_neg hC,hTerminal,PMF.bind_const,hFallback]
    | guess b =>
      simp only [hTerminal,PMF.bind_const]

theorem nativeRealLoop_initial (F : PRFFamily) (A : RestrictedDec.Adversary) (cfg : Config)
    (n s ell : ℕ) (raw keys rows : Str) (slot : ℕ × Bool) (cut : ℕ) (fresh : Bool)
    (pool : List (Label n)) (key : Label n) (st : Str)
    (hCtx : RealReplayContext F cfg.1 n (A.p.eval n) s ell raw keys rows slot cut fresh pool key)
    (hClock : replayWorkClock n (A.p.eval n) ≤ cfg.2.1.length)
    (hBlock : cfg.2.2.length = A.p.eval n+1+(2*n+1)*(cellCap (A.p.eval n)/4))
    (hLen : pool.length=A.p.eval n) :
    runFairBlocks (localReplayStep A.f (actualReplies (prfWord F))) cfg (A.p.eval n+1)
      (false,false,numFrame 0 0 [] st (encNat n)) =
    selectedBankOracle F A n s ell raw keys rows slot cut (cut+fresh.toNat) (F n key) pool st := by
  rw [← hLen]
  rw [nativeRealLoop F A cfg n s ell raw keys rows slot cut fresh pool key
    hCtx hClock hBlock hLen pool 0 0 [] st (encNat n) (by simp) (by simp) (by decide) (by simp) (by simp)]
  exact typedSelectedLoop_oracle F A n s ell raw keys rows slot cut _ (F n key) pool st

end PPSLattice.GarbRows

end FILE_GarbNativeRealLoop

section FILE_GarbSelectedPadding

set_option autoImplicit false
set_option maxHeartbeats 3000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem inputBits_take_setup (n s ell : ℕ) (raw x : Str) (hx : x.length=ell) :
    inputBits n s ell (raw.take ((2*n+1)*ell)) x=inputBits n s ell raw x := by
  unfold inputBits
  congr 1
  apply List.ext_getElem
  · simp [tapeLabels]
  · intro j h₁ h₂
    have hj : j < ell := by simpa [tapeLabels,hx] using h₁
    simp only [tapeLabels,List.getElem_mapIdx,rawKey_take_prefix n ell j raw hj]

theorem realTables_key_congr {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K L : ℕ → WireKeys n) (i b : ℕ) (gs : List FixedTopology.Gate)
    (hs : FixedTopology.WellScoped b gs) (hk : ∀ j < b+gs.length,K j=L j) :
    realTables F nonce i b K gs=realTables F nonce i b L gs := by
  induction gs generalizing i b with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨h₁,h₂,h₃⟩ := hs
    have h₁' := hk g.left (by simp only [List.length_cons]; omega)
    have h₂' := hk g.right (by simp only [List.length_cons]; omega)
    have h₃' := hk b (by simp)
    have ht := ih (i+1) (b+1) h₃ (fun j hj => hk j (by simp only [List.length_cons]; omega))
    simp only [realTables,h₁',h₂',h₃',ht]

theorem hybridTraceFromRows_key_congr {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K L : ℕ → WireKeys n) (cut i : ℕ) (x : Str) (gs : List FixedTopology.Gate)
    (rows : List (Table (n+1))) (hs : FixedTopology.WellScoped x.length gs)
    (hk : ∀ j < x.length+gs.length,K j=L j) :
    hybridTraceFromRows F nonce K cut i x gs rows=hybridTraceFromRows F nonce L cut i x gs rows := by
  induction gs generalizing i x rows with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨h₁,h₂,h₃⟩ := hs
    have h₁' := hk g.left (by simp only [List.length_cons]; omega)
    have h₂' := hk g.right (by simp only [List.length_cons]; omega)
    have h₃' := hk x.length (by simp)
    have hLen : (FixedTopology.step x g).length=x.length+1 := by simp [FixedTopology.step]
    have hScope : FixedTopology.WellScoped (FixedTopology.step x g).length gs := hLen ▸ h₃
    have ht := ih (i+1) (FixedTopology.step x g) rows.tail hScope (fun j hj =>
      hk j (by rw [hLen] at hj; simp only [List.length_cons]; omega))
    simp only [hybridTraceFromRows,h₁',h₂',h₃',ht]

theorem realOutputMasks_key_congr {n : ℕ} (K L : ℕ → WireKeys n) (outs : List ℕ)
    (h : ∀ i ∈ outs,K i=L i) :
    realOutputMasks K outs=realOutputMasks L outs := by
  unfold realOutputMasks
  apply List.map_congr_left
  intro i hi
  rw [h i hi]

theorem realBits_key_congr {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K L : ℕ → WireKeys n) (ell s : ℕ) (C : RestrictedDec.Circuit) (hE : 0<ell)
    (h : ∀ j < ell+(FixedTopology.compile ell s C).1.length,K j=L j) :
    realBits F nonce K ell s C=realBits F nonce L ell s C := by
  obtain ⟨hScope,hOut⟩ := FixedTopology.compile_wellScoped ell s C hE
  simp only [realBits,realTables_key_congr F nonce K L 0 ell _ hScope h,
    realOutputMasks_key_congr K L _ (fun j hj => h j (hOut j hj))]

theorem fullKey_take_setup (n ell j : ℕ) (raw keys : Str) :
    fullKey n ell (raw.take ((2*n+1)*ell)) keys j=fullKey n ell raw keys j := by
  by_cases h : j<ell
  · simpa only [fullKey,if_pos h] using rawKey_take_prefix n ell j raw h
  · simp only [fullKey,if_neg h]

theorem circuitWithNonce_take_setup (F : PRFFamily) (n s ell : ℕ) (raw nonce : Str)
    (C : RestrictedDec.Circuit) (hE : 0<ell) :
    circuitWithNonce F n s ell (raw.take ((2*n+1)*ell)) nonce C=circuitWithNonce F n s ell raw nonce C := by
  unfold circuitWithNonce
  congr 1
  funext keys
  exact realBits_key_congr (F n) nonce _ _ ell s C hE (fun j _ => fullKey_take_setup n ell j raw keys)

theorem readTables_take_prefix (n g : ℕ) (raw : Str) :
    readTables n g (raw.take (4*n*g))=readTables n g raw := by
  induction g generalizing raw with
  | zero => rfl
  | succ g ih =>
    rw [Nat.mul_succ]
    simp only [readTables,List.drop_take,Nat.add_sub_cancel,ih]
    congr 1
    apply congrArg (tableBits n).symm
    funext j
    unfold readLabel
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt
      (j.isLt.trans_le (Nat.le_add_left _ _))]

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

/-- Circuit rendering and its marker are determined by the key bank and row
prefixes up to the last gate and the declared inputs. -/
theorem selectedRealWord_prefix (F : PRFFamily) (n s ell : ℕ) (raw keys rows : Str)
    (slot : ℕ × Bool) (cut phaseCut : ℕ) (c : ChallengeStop n)
    (hI : c.input.length=ell) (hE : 0<ell) :
    let gs := FixedTopology.compile ell s c.circuit
    let cap := gs.1.length
    let K := fullKey n ell raw keys
    let L := fullKey n ell (raw.take ((2*n+1)*ell)) (keys.take ((2*n+1)*cap))
    selectedRealWord (F n) (List.ofFn c.nonce) L c.input gs.1 gs.2 slot.1 slot.2 cut phaseCut
      (readTables (n+1) cap (rows.take (4*(n+1)*cap))) =
    selectedRealWord (F n) (List.ofFn c.nonce) K c.input gs.1 gs.2 slot.1 slot.2 cut phaseCut
      (readTables (n+1) cap rows) := by
  dsimp only
  rw [readTables_take_prefix]
  let gs := FixedTopology.compile ell s c.circuit
  let K := fullKey n ell raw keys
  let L := fullKey n ell (raw.take ((2*n+1)*ell)) (keys.take ((2*n+1)*gs.1.length))
  have hlk (j : ℕ) (hj : j<c.input.length+gs.1.length) : L j=K j :=
    fullKey_take_prefix n ell gs.1.length j raw keys (by simpa only [hI] using hj)
  obtain ⟨hs,ho⟩ := FixedTopology.compile_wellScoped ell s c.circuit hE
  have hS : FixedTopology.WellScoped c.input.length gs.1 := by simpa only [hI] using hs
  change selectedRealWord (F n) _ L _ _ _ _ _ _ _ _ =
    selectedRealWord (F n) _ K _ _ _ _ _ _ _ _
  unfold selectedRealWord
  rw [electedKey_key_congr L K _ _ cut hS hlk,
    hybridTraceFromRows_key_congr (F n) _ L K _ 0 _ _ _ hS hlk,
    realOutputMasks_key_congr L K gs.2 (fun j hj => hlk j (by simpa only [hI] using ho j hj))]

end PPSLattice.GarbRows

end FILE_GarbSelectedPadding

section FILE_GarbSelectedBankAverage

set_option autoImplicit false
set_option maxHeartbeats 3500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem afterSelected_take_setup (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (hE : 0<ell) (tape : List (Label n)) (x st ct : Str) :
    (replayNonceTape (nonceStep F A n s ell (raw.take ((2*n+1)*ell)) 0)
      tape (.active 2 x st ct)).bind readGuess =
    (replayNonceTape (nonceStep F A n s ell raw 0)
      tape (.active 2 x st ct)).bind readGuess := by
  rw [← afterSelected_reference,← afterSelected_reference]
  exact afterSelected_congr A n s _ _ (fun nonce C _ =>
    circuitWithNonce_take_setup F n s ell raw (List.ofFn nonce) C hE) tape st ct

theorem finishBankReal_average (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell g : ℕ) (raw : Str) (slot : ℕ × Bool) (cut phaseCut : ℕ)
    (c : ChallengeStop n) (hE : 0<ell) (hX : c.input.length=ell)
    (hG : (FixedTopology.compile ell s c.circuit).1.length ≤ g) :
    ((AvgPHETH.uniformDist ((2*n+1)*g)).bind fun keys =>
      (AvgPHETH.uniformDist (4*(n+1)*g)).bind fun rows =>
        finishBankReal F A n s ell raw keys rows slot cut phaseCut c) =
    finishSelected F A n s ell (raw.take ((2*n+1)*ell)) cut phaseCut slot c := by
  obtain ⟨wire,side⟩ := slot
  let C := FixedTopology.compile ell s c.circuit
  have hKeys := HILLBridge.uniformDist_take (Nat.mul_le_mul_left (2*n+1) hG)
  have hRows := HILLBridge.uniformDist_take (Nat.mul_le_mul_left (4*(n+1)) hG)
  simp only [finishSelected,if_pos (And.intro hX hE)]
  rw [← hKeys]
  simp only [PMF.bind_map,Function.comp_def]
  congr 1
  funext keys
  rw [← hRows]
  simp only [PMF.bind_map,Function.comp_def]
  by_cases hM : electedKey (fullKey n ell (raw.take ((2*n+1)*ell))
      (keys.take ((2*n+1)*C.1.length))) c.input C.1 cut=some (wire,side)
  · dsimp only [C] at hM
    simp only [show electedKey (fullKey n ell (raw.take ((2*n+1)*ell))
          (keys.take ((2*n+1)*(FixedTopology.compile ell s c.circuit).1.length))) c.input
          (FixedTopology.compile ell s c.circuit).1 cut=some (wire,side) from hM,if_true]
    congr 1
    funext rows
    have hw := (selectedRealWord_prefix F n s ell raw keys rows (wire,side) cut phaseCut c hX hE).symm
    simp only [finishBankReal]
    rw [hw]
    simp only [selectedRealWord,if_pos hM,Option.elim_some]
    symm
    exact afterSelected_take_setup F A n s ell raw hE c.remaining c.input c.state _
  · dsimp only [C] at hM
    have hImp (rows : Str) : finishBankReal F A n s ell raw keys rows (wire,side) cut phaseCut c=PMF.pure false := by
      simp only [finishBankReal]
      rw [← selectedRealWord_prefix F n s ell raw keys rows (wire,side) cut phaseCut c hX hE]
      simp only [selectedRealWord,if_neg hM,Option.elim_none]
    simp only [show ¬electedKey (fullKey n ell (raw.take ((2*n+1)*ell))
          (keys.take ((2*n+1)*(FixedTopology.compile ell s c.circuit).1.length))) c.input
          (FixedTopology.compile ell s c.circuit).1 cut=some (wire,side) from hM,if_false,hImp,PMF.bind_const]

theorem selectedBankReal_average (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (slot : ℕ × Bool) (cut phaseCut : ℕ)
    (tape : List (Label n)) (st : Str)
    (hE : 0<ell) (hS : s ≤ A.p.eval n) (hP : ell ≤ A.p.eval n) :
    let g := cellCap (A.p.eval n)/4
    ((AvgPHETH.uniformDist ((2*n+1)*g)).bind fun keys =>
      (AvgPHETH.uniformDist (4*(n+1)*g)).bind fun rows =>
        selectedBankReal F A n s ell raw keys rows slot cut phaseCut tape st) =
    let setup := raw.take ((2*n+1)*ell)
    (beforeSelected A n s ell (inputBits n s ell setup)
      (fun nonce C => circuitWithNonce F n s ell setup (List.ofFn nonce) C)
      slot.1 slot.2 tape 0 [] st (encNat n)).bind
        (fun q => q.elim (PMF.pure false) (finishSelected F A n s ell setup cut phaseCut slot)) := by
  dsimp only
  let G := cellCap (A.p.eval n)/4
  let D := AvgPHETH.uniformDist ((2*n+1)*G)
  let R := AvgPHETH.uniformDist (4*(n+1)*G)
  let setup := raw.take ((2*n+1)*ell)
  let preLaw := beforeSelected A n s ell (inputBits n s ell raw)
    (fun nonce C => circuitWithNonce F n s ell raw (List.ofFn nonce) C)
    slot.1 slot.2 tape 0 [] st (encNat n)
  change (D.bind fun keys => R.bind fun rows =>
    preLaw.bind fun q => q.elim (PMF.pure false) (finishBankReal F A n s ell raw keys rows slot cut phaseCut)) = _
  have hPrefix : preLaw = beforeSelected A n s ell (inputBits n s ell setup)
      (fun nonce C => circuitWithNonce F n s ell setup (List.ofFn nonce) C)
      slot.1 slot.2 tape 0 [] st (encNat n) := by
    apply beforeSelected_congr
    · exact fun x hx _ => (inputBits_take_setup n s ell raw x hx).symm
    · exact fun nonce C _ => (circuitWithNonce_take_setup F n s ell raw (List.ofFn nonce) C hE).symm
  rw [← hPrefix]
  have hMove (keys : Str) : (R.bind fun rows =>
      preLaw.bind fun q => q.elim (PMF.pure false) (finishBankReal F A n s ell raw keys rows slot cut phaseCut)) =
      preLaw.bind fun q => R.bind fun rows =>
        q.elim (PMF.pure false) (finishBankReal F A n s ell raw keys rows slot cut phaseCut) :=
    PMF.bind_comm _ _ _
  simp only [hMove]
  rw [PMF.bind_comm D preLaw]
  apply bind_congr_support
  intro q hQ
  cases q with
  | none => simp only [Option.elim_none,PMF.bind_const]
  | some c =>
    obtain ⟨hX,_,hO⟩ := beforeSelected_support A n s ell (inputBits n s ell raw) _
      slot.1 slot.2 tape 0 [] st (encNat n) (by simp) c hQ
    have hg := compile_cells_le s ell (A.p.eval n) c.circuit hS hP hO
    have hG : (FixedTopology.compile ell s c.circuit).1.length ≤ G := by dsimp only [G]; omega
    exact finishBankReal_average F A n s ell G raw slot cut phaseCut c hE hX hG

end PPSLattice.GarbRows

end FILE_GarbSelectedBankAverage

section FILE_GarbRealKeyAverage

set_option autoImplicit false
set_option maxHeartbeats 3500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- Putting the independent PRF seed into the guessed slot leaves the original
joint padded key law intact. The conditional source replay can then discard
every unused part of the setup, internal-key and replacement banks. -/
theorem selectedBankOracle_average (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (slot : ℕ × Bool) (cut phaseCut : ℕ) (tape : List (Label n)) (st : Str)
    (hE : 0<ell) (hS : s ≤ A.p.eval n) (hP : ell ≤ A.p.eval n) (hCut : cut ≤ phaseCut) :
    let p := A.p.eval n
    let g := cellCap p/4
    ((PMF.uniformOfFintype (Label n)).bind fun key =>
      (AvgPHETH.uniformDist ((2*n+1)*p)).bind fun raw =>
      (AvgPHETH.uniformDist ((2*n+1)*g)).bind fun keys =>
      (AvgPHETH.uniformDist (4*(n+1)*g)).bind fun rows =>
        selectedBankOracle F A n s ell raw keys rows slot cut phaseCut (F n key) tape st) =
    ((publicScheme F).setup n s ell).bind fun raw =>
      (beforeSelected A n s ell (inputBits n s ell raw)
        (fun nonce C => circuitWithNonce F n s ell raw (List.ofFn nonce) C)
        slot.1 slot.2 tape 0 [] st (encNat n)).bind
          (fun q => q.elim (PMF.pure false) (finishSelected F A n s ell raw cut phaseCut slot)) := by
  dsimp only
  let p := A.p.eval n
  let g := cellCap p/4
  let U := PMF.uniformOfFintype (Label n)
  let S := AvgPHETH.uniformDist ((2*n+1)*p)
  let K := AvgPHETH.uniformDist ((2*n+1)*g)
  let R := AvgPHETH.uniformDist (4*(n+1)*g)
  let joint := S.bind fun raw => K.map (raw, ·)
  let f (tapes : Str × Str) :=
    R.bind fun rows => selectedBankReal F A n s ell tapes.1 tapes.2 rows slot cut phaseCut tape st
  have hCouple : (U.bind fun key => S.bind fun raw => K.bind fun keys => R.bind fun rows =>
      selectedBankOracle F A n s ell raw keys rows slot cut phaseCut (F n key) tape st) =
      (U.bind fun key => (joint.map (placeOracleKey ell p g slot.1 slot.2 key)).bind f) := by
    apply congrArg (PMF.bind U)
    funext key
    simp only [joint,PMF.map_bind,PMF.map_comp,PMF.bind_bind,PMF.bind_map,Function.comp_def,f]
    apply bind_congr_support
    intro raw hRaw
    apply bind_congr_support
    intro keys hKeys
    apply congrArg (PMF.bind R)
    funext rows
    exact selectedBankOracle_actual F A n s ell raw keys rows slot cut phaseCut key tape st
      hE hS hP (uniformDist_support_length _ hRaw).ge
      (uniformDist_support_length _ hKeys).ge hCut
  rw [hCouple]
  rw [← PMF.bind_bind,placeOracleKey_preserves]
  simp only [joint,PMF.bind_bind,PMF.bind_map,Function.comp_def,f]
  have hSetup := HILLBridge.uniformDist_take (Nat.mul_le_mul_left (2*n+1) hP)
  change _ = (AvgPHETH.uniformDist ((2*n+1)*ell)).bind _
  rw [← hSetup,PMF.bind_map]
  apply congrArg (PMF.bind S)
  funext raw
  exact selectedBankReal_average F A n s ell raw slot cut phaseCut tape st hE hS hP

end PPSLattice.GarbRows

end FILE_GarbRealKeyAverage

section FILE_GarbRealOuterAverage

set_option autoImplicit false
set_option maxHeartbeats 4800000
open Polynomial QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

/-- The exact independent padded real experiment is the source experiment
averaged over both public guesses. -/
theorem selectedRealOuter_eq_averagedMarkedGame (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n : ℕ) (hn : 1 ≤ n) :
    selectedRealOuter F A fresh n = averagedMarkedGame F A n fresh := by
  classical
  let p := A.p.eval n
  let Keys := PMF.uniformOfFintype (Label n)
  let Ann := A.activate n [] (BeyondDS.tup [])
  let Cuts := PMF.uniformOfFintype (Fin (2^(cellBits A n)))
  let Slots := PMF.uniformOfFintype (Fin (2^(wireSideBits A n)))
  let Nonces := nonceSupply n p
  let K (key : Label n) (ann : Str × Str) (c : Fin (2^cellBits A n))
      (v : Fin (2^wireSideBits A n)) (t : List (Label n)) :=
    (AvgPHETH.uniformDist ((2*n+1)*p)).bind fun raw =>
      (AvgPHETH.uniformDist ((2*n+1)*(cellCap p/4))).bind fun keys =>
        (AvgPHETH.uniformDist (4*(n+1)*(cellCap p/4))).bind fun rows =>
          selectedRealPrelude F A fresh n key (canonicalAnnouncement ann) c.val v.val t raw keys rows
  have hSwap (ann : Str × Str) : (Keys.bind fun key =>
      Cuts.bind fun cut => Slots.bind fun slot => Nonces.bind (K key ann cut slot)) =
      (Cuts.bind fun cut => Slots.bind fun slot => Nonces.bind fun tape =>
        Keys.bind fun key => K key ann cut slot tape) := by
    rw [PMF.bind_comm Keys Cuts]
    apply congrArg (PMF.bind Cuts)
    funext cut
    rw [PMF.bind_comm Keys Slots]
    apply congrArg (PMF.bind Slots)
    funext slot
    exact PMF.bind_comm Keys Nonces _
  unfold averagedMarkedGame guessedSlot
  change (Keys.bind fun key => Ann.bind fun ann => Cuts.bind fun cut =>
    Slots.bind fun slot => Nonces.bind (K key ann cut slot)) = _
  rw [PMF.bind_comm Keys Ann]
  simp only [hSwap]
  rw [PMF.bind_comm Ann Cuts]
  apply congrArg (PMF.bind Cuts)
  funext cut
  rw [PMF.bind_comm Ann Slots]
  apply congrArg (PMF.bind Slots)
  funext guess
  rw [← selectedReference_eq F A n cut.val (cut.val+fresh.toNat) guess]
  unfold selectedReference
  apply bind_congr_support
  intro ann hAnn
  dsimp only [K]
  let s := BeyondDS.decNat ((BeyondDS.untup ann.2).getD 0 [])
  let ell := BeyondDS.decNat ((BeyondDS.untup ann.2).getD 1 [])
  have hMove := (activate_move_bound A n [] (BeyondDS.tup []) ann hAnn).2
  have hs : s ≤ p := (public_params_bound ann.2 0).trans hMove
  have he : ell ≤ p := (public_params_bound ann.2 1).trans hMove
  have hAnn' : canonicalAnnouncement ann = (ann.1,encNat s,encNat ell) := canonicalAnnouncement_exact ann
  by_cases hOK : 1 ≤ s ∧ 1 ≤ ell
  · rw [if_pos hOK]
    rw [PMF.bind_comm ((publicScheme F).setup n s ell) Nonces]
    apply congrArg (PMF.bind Nonces)
    funext nonces
    by_cases hN : nonces.Nodup
    · have hr (key : Label n) (raw keys rows : Str) :
          selectedRealPrelude F A fresh n key (canonicalAnnouncement ann) cut.val guess.val nonces raw keys rows =
            selectedBankOracle F A n s ell raw keys rows (decodeSlot guess.val)
              cut.val (cut.val+fresh.toNat) (F n key) nonces ann.1 := by
        simp only [selectedRealPrelude,hAnn',BeyondDS.decNat_encNat_checked,hn,hOK.1,hOK.2,hN,
          and_self,if_true]
      simp only [hr,if_pos hN]
      exact selectedBankOracle_average F A n s ell (decodeSlot guess.val) cut.val
        (cut.val+fresh.toNat) nonces ann.1 hOK.2 hs he (Nat.le_add_right _ _)
    · simp only [selectedRealPrelude,hAnn',BeyondDS.decNat_encNat_checked,hN,and_false,if_false,PMF.bind_const]
  · have hBad (key : Label n) (nonces : List (Label n)) (raw keys rows : Str) :
        selectedRealPrelude F A fresh n key (canonicalAnnouncement ann) cut.val guess.val nonces raw keys rows =
          PMF.pure false := by
      simp only [selectedRealPrelude,hAnn',BeyondDS.decNat_encNat_checked]
      exact if_neg (fun hh => hOK ⟨hh.2.1,hh.2.2.1⟩)
    rw [if_neg hOK]
    simp only [hBad,PMF.bind_const]

/-- All real-oracle outer identities reduce to the exact per-input
native local replay law. -/
theorem realGame_native_batch_eq_averagedMarkedGame (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n : ℕ) (hn : 1 ≤ n)
    (hReplay : RealPreludeReplayLaw F A fresh n ((replayCollectionBudget A).eval n)) :
    realGame F (batchAdversary (prepareReplay A fresh) (straightReplay A.f (prfWord F))
      (replayCollectionBudget A)) n = averagedMarkedGame F A n fresh := by
  rw [realGame_eq_selectedRealOuter F A fresh n hn hReplay]
  exact selectedRealOuter_eq_averagedMarkedGame F A fresh n hn

end PPSLattice.GarbRows

end FILE_GarbRealOuterAverage

section FILE_GarbNormalizedRealTape

set_option autoImplicit false
set_option maxHeartbeats 4300000
open Polynomial QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF ReactiveTape

private theorem replayContext_replace_localTape (A : RestrictedDec.Adversary) (fresh : Bool)
    (n total : ℕ) (b : ReplayTapeParts) (memo : Memo) (raw : Str) :
    let mk (parts : ReplayTapeParts) := preparedReplayState
      (prepareReplayFromParts A fresh (encNat n) total parts).1 memo
    let old := mk b
    let new := mk {b with localTape := raw}
    new.1.1 = BeyondDS.tup ((BeyondDS.untup old.1.1).set 16 raw) ∧
      new.1.2 = old.1.2 ∧ new.2.1 = old.2.1 ∧ new.2.2 = raw := by
  simp only [preparedReplayState,prepareReplayFromParts,BeyondDS.decNat_encNat_checked,
    BeyondDS.untup_tup_checked,List.take_succ_cons,List.take_zero,List.drop_succ_cons,
    List.drop_zero,List.cons_append,List.nil_append,List.getD_cons_succ,List.getD_cons_zero]
  exact ⟨rfl,trivial,trivial,trivial⟩

private theorem replayClockAgreement_set_tape (ctx raw : Str) :
    ReplayClockAgreement (BeyondDS.tup ((BeyondDS.untup ctx).set 16 raw)) ctx := by
  have hField (i : ℕ) (hi : i ≠ 16) :
      replayField (BeyondDS.tup ((BeyondDS.untup ctx).set 16 raw)) i = replayField ctx i := by
    simp only [replayField,BeyondDS.untup_tup_checked,List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne hi.symm]
  exact ⟨fun i hi => hField i (by omega),congrArg List.length (hField 13 (by decide))⟩

theorem normalizedRealObserver_run_override (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n total : ℕ) (key : Label n) (b : ReplayTapeParts)
    (hReady : preparedPartsReady A n b = true) (raw : Str) :
    let prep := prepareReplayFromParts A fresh (encNat n) total b
    let state := preparedReplayState prep.1 (replayRealMemo (F n) key prep.2)
    normalizedRealObserver A F fresh n total key {b with localTape := raw} =
      run (localReplayStep A.f (actualReplies (prfWord F)))
        (replayField prep.1 14,(state.1,state.2.1,raw)) := by
  let prep := prepareReplayFromParts A fresh (encNat n) total b
  let other := prepareReplayFromParts A fresh (encNat n) total {b with localTape := raw}
  let memo := replayRealMemo (F n) key prep.2
  let state := preparedReplayState prep.1 memo
  let alt := preparedReplayState other.1 memo
  change straightReplay A.f (prfWord F) (other.1,memo) =
    run (localReplayStep A.f (actualReplies (prfWord F))) (replayField prep.1 14,(state.1,state.2.1,raw))
  have hReady' : preparedPartsReady A n {b with localTape := raw} = true := hReady
  rw [straightReplay_preparedReplayState]
  have hRead : (replayField other.1 18).head?.getD false = true :=
    (preparedParts_ready_read A fresh n total {b with localTape := raw}).trans hReady'
  rw [hRead,Bool.true_and]
  obtain ⟨hCtx,hSizes,hFrame,hTape⟩ := replayContext_replace_localTape A fresh n total b memo raw
  have hAgreement : ReplayClockAgreement alt.1.1 state.1.1 := by
    change ReplayClockAgreement
      (preparedReplayState other.1 memo).1.1 (preparedReplayState prep.1 memo).1.1
    rw [hCtx]
    exact replayClockAgreement_set_tape _ _
  change run (localReplayStep A.f (actualReplies (prfWord F))) (replayField other.1 14,alt) = _
  have hAlt : alt = (alt.1,state.2.1,raw) := by
    apply Prod.ext
    · rfl
    · exact Prod.ext (show alt.2.1 = state.2.1 from hFrame) (show alt.2.2 = raw from hTape)
  rw [hAlt]
  apply run_length_clocks
  · exact replayStep_clock_congr A.f (prfWord F) hAgreement
  · exact congrArg (fun z : Str × Str => z.1.length) hSizes
  · exact congrArg (fun z : Str × Str => z.2.length) hSizes
  · simp only [other,prep,replayField,prepareReplayFromParts,BeyondDS.untup_tup_checked,
      List.getD_cons_succ,List.getD_cons_zero]

private theorem realPrelude_ready_iff (A : RestrictedDec.Adversary) (n : ℕ) (b : ReplayTapeParts)
    (pool : List (Label n)) (hPool : nonceWords (encNat n) (A.p.eval n) b.nonceTape = pool.map List.ofFn) :
    let ann := prepareAnnouncement A (encNat n,b.announcement)
    preparedPartsReady A n b = true ↔
      1 ≤ n ∧ 1 ≤ BeyondDS.decNat ann.2.1 ∧ 1 ≤ BeyondDS.decNat ann.2.2 ∧ pool.Nodup := by
  have hOfFn : Function.Injective (List.ofFn : Label n → Str) := by
    intro a a' h
    have hRead (v : Label n) : readLabel n (List.ofFn v) = v := by
      simpa only [List.append_nil] using readLabel_ofFn_append v []
    rw [← hRead a,← hRead a',h]
  have hN : (pool.map List.ofFn).Nodup ↔ pool.Nodup :=
    ⟨List.Nodup.of_map _,fun h => h.map hOfFn⟩
  simp only [preparedPartsReady,Bool.and_eq_true,decide_eq_true_eq,hPool,wireNodup_eq,hN,and_assoc]

theorem realPreludeReplayLaw_verified (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n total : ℕ) (hn : 1 ≤ n)
    (hTotal : replayWorkClock n (A.p.eval n) ≤ total) :
    RealPreludeReplayLaw F A fresh n total := by
  classical
  intro key b hb
  let p := A.p.eval n
  let G := cellCap p/4
  let block := p+1+(2*n+1)*G
  let ann := prepareAnnouncement A (encNat n,b.announcement)
  let prep := prepareReplayFromParts A fresh (encNat n) total b
  let pool := realPreludeNonces A n b.nonceTape
  let memo := replayRealMemo (F n) key prep.2
  let state := preparedReplayState prep.1 memo
  let fuel := replayField prep.1 14
  obtain ⟨nonces,hNonce⟩ := supportedNonceWords_indexed n p hn b.nonceTape hb.nonces
  have hPool : pool = List.ofFn nonces := by
    have hRead (v : Label n) : readLabel n (List.ofFn v) = v := by
      simpa only [List.append_nil] using readLabel_ofFn_append v []
    change (nonceWords (encNat n) p b.nonceTape).map (readLabel n) = _
    rw [hNonce,List.map_ofFn]
    simp only [Function.comp_def,hRead]
  have hPool' : nonceWords (encNat n) p b.nonceTape = pool.map List.ofFn := by
    rw [hPool,hNonce,List.map_ofFn]
    rfl
  have hLen : pool.length = p := by simp only [hPool,List.length_ofFn]
  have hGuard := realPrelude_ready_iff A n b pool hPool'
  change (AvgPHETH.uniformDist ((p+1)*block)).map
    (fun raw => normalizedRealObserver A F fresh n total key {b with localTape := raw}) =
      selectedRealPrelude F A fresh n key ann (decBin b.cellGuess) (decBin b.slotGuess)
        pool b.setupTape b.keyTape b.rowTape
  cases hReady : preparedPartsReady A n b with
  | false =>
    have hNo : ¬ (1 ≤ n ∧ 1 ≤ BeyondDS.decNat ann.2.1 ∧ 1 ≤ BeyondDS.decNat ann.2.2 ∧ pool.Nodup) := by
      intro h
      have hr := hGuard.mpr h
      simp only [hReady,Bool.false_eq_true] at hr
    have hObserver : (fun raw => normalizedRealObserver A F fresh n total key {b with localTape := raw}) =
        Function.const Str false := by
      funext raw
      unfold normalizedRealObserver
      rw [straightReplay_preparedReplayState,preparedParts_ready_read]
      change (preparedPartsReady A n b && _) = false
      rw [hReady,Bool.false_and]
    rw [hObserver,PMF.map_const]
    symm
    exact if_neg hNo
  | true =>
    let clock : Str := List.replicate (min (replayWorkClock n p) total) false
    have hG : G ≤ (clock).length := by
      simp only [clock,List.length_replicate]
      rw [min_eq_left (show replayWorkClock n p ≤ total from hTotal)]
      unfold replayWorkClock
      let m := p+G+2
      have hm : G ≤ m := by dsimp only [m]; omega
      have hp := Nat.le_self_pow (by decide : 3 ≠ 0) m
      exact hm.trans (hp.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    have hReq : prep.2 = batchRequests clock (List.ofFn (fun i => List.ofFn (nonces i))) G := by
      unfold prep
      rw [preparedParts_requests_at_ready A fresh n total b hReady,hNonce]
    have hMemo : ∀ nonce ∈ pool, ∀ j < G, ∀ r port,
        readLabel (n+1) (replayLookup (padAddress (List.ofFn nonce) j r port) memo) =
          F n key (padAddress (List.ofFn nonce) j r port) := by
      intro nonce hMem j hj r port
      rw [hPool] at hMem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hMem
      unfold memo
      rw [hReq]
      exact replayRealMemo_indexed_lookup (F n) key clock nonces hG (i,⟨j,hj⟩,r,port)
    obtain ⟨hCtx,hFuel,hClock,hBlock,hFrame,_⟩ :=
      prepareReplayFromParts_realContext F A fresh n total key b hb hTotal pool hPool' hReady memo hMemo
    have hObserver : (fun raw => normalizedRealObserver A F fresh n total key {b with localTape := raw}) =
        (fun raw => run (localReplayStep A.f (actualReplies (prfWord F)))
          (fuel,(state.1,state.2.1,raw))) := funext
      (normalizedRealObserver_run_override F A fresh n total key b hReady)
    rw [hObserver,show (p+1)*block = fuel.length*state.1.2.2.length by rw [hFuel,hBlock],
      run_uniform_tape,hFuel,hFrame]
    have hg : 1 ≤ n ∧ 1 ≤ BeyondDS.decNat ann.2.1 ∧ 1 ≤ BeyondDS.decNat ann.2.2 ∧ pool.Nodup := hGuard.mp hReady
    unfold selectedRealPrelude
    rw [if_pos hg]
    exact nativeRealLoop_initial F A state.1 n _ _ _ _ _ _ _ fresh pool key ann.1 hCtx hClock hBlock hLen

private theorem prepareReplay_real_exact_proof (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n : ℕ) (hn : 1 ≤ n) :
    realGame F (batchAdversary (prepareReplay A fresh) (straightReplay A.f (prfWord F))
      (replayCollectionBudget A)) n = averagedMarkedGame F A n fresh :=
  realGame_native_batch_eq_averagedMarkedGame F A fresh n hn
    (realPreludeReplayLaw_verified F A fresh n _ hn (replayCollectionBudget_workClock A n))

end PPSLattice.GarbRows

end FILE_GarbNormalizedRealTape

set_option autoImplicit false
open QAlgorithms.Complexity PPSLattice OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GarbRows PPSLattice.UniformPRF
theorem solution (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n : ℕ) (hn : 1 ≤ n) :
    realGame F (replayDistinguisher F A fresh) n = averagedMarkedGame F A n fresh := by
  exact PPSLattice.GarbRows.prepareReplay_real_exact_proof F A fresh n hn
