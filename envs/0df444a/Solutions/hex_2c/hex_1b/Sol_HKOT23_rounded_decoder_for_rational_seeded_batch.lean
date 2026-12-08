-- Prove2me | solution 1 for HKOT23.rounded_decoder_for_rational_seeded_batch
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T19:08:58.031496+00:00
-- url     : https://prove2.me/submissions/46476885-e368-463d-82f0-1c5f2b7e32cc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_98.hex_0c.Thm_section5_boolean_list_compile
import Theorems.hex_85.hex_82.Thm_section5_affine_copy_circuit

import Theorems.hex_7a.hex_78.Thm_HKOT23_rounded_batch_boolean_program
import Mathlib
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_dc.hex_3b.Def_QAlgorithms_Defs_SchurUnitaryEnsembles
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Thm410Router

private theorem values_length (l : List BoolGate) (v : List Bool) :
    (section5_boolean_values l v).length = v.length + l.length := by
  induction l generalizing v with
  | nil => simp [section5_boolean_values]
  | cons g l ih =>
    change (section5_boolean_values l (v ++ [g.value v])).length = v.length + (g :: l).length
    simp [ih]
    omega

private theorem values_prefix (l : List BoolGate) (v : List Bool)
    (j : ℕ) (hj : j < v.length) :
    (section5_boolean_values l v).getD j false = v.getD j false := by
  induction l generalizing v with
  | nil => rfl
  | cons g l ih =>
    change (section5_boolean_values l (v++[g.value v])).getD j false = _
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ hj]

private theorem sequential_action {m : ℕ} (a c : Circuit gatesRev m)
    (v : EuclideanSpace ℂ (Qubits m)) :
    act (Circuit.unitary (a ++ c)) v = act c.unitary (act a.unitary v) := by
  simp only [Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]
  simp [act, Matrix.mulVec_mulVec]

private theorem compile_retaining_input {n r : ℕ} (C : BoolCircuit n r) (hC : C.WellFormed) :
    ∃ (c : Circuit gatesRev (n+(C.size+r))) (out : Fin r ↪ Fin (n+(C.size+r))),
      c.size ≤ 3*C.size+2*r ∧
      ∀ x : Qubits n, ∃ z : Qubits (n+(C.size+r)),
        act c.unitary (ket (Fin.append x (fun _ : Fin (C.size+r) => false))) = ket z ∧
        (∀ i : Fin n, z (i.castAdd (C.size+r)) = x i) ∧
        ∀ j, z (out j) = C.eval x j := by
  let m := n+(C.size+r)
  let src (i : Fin r) : Fin m := ⟨C.outputs i, Nat.lt_of_lt_of_le (hC.2 i) (by simp [m,BoolCircuit.size])⟩
  let dst : Fin r ↪ Fin m :=
    ⟨fun i => ⟨n+C.size+i, by dsimp [m]; omega⟩,
      by intro i j h; apply Fin.ext; have H := congrArg Fin.val h; dsimp at H; omega⟩
  have hdisj : ∀ i j, src i ≠ dst j := by
    intro i j h
    have H := congrArg Fin.val h
    change C.outputs i = n+C.size+j at H
    have hout : C.outputs i < n+C.size := hC.2 i
    omega
  obtain ⟨a, ha, haAct⟩ := section5_boolean_list_compile C.gates m n
    (by change n+C.size ≤ m; dsimp [m]; omega)
    (fun k hk => hC.1 ⟨k,hk⟩)
  obtain ⟨c, hc, hcAct⟩ := section5_affine_copy_circuit src dst (fun _ => false) hdisj
  refine ⟨a ++ c,dst, ?_, ?_⟩
  · simp only [Circuit.size, List.length_append]
    exact Nat.add_le_add ha hc
  intro x
  let y := section5_boolean_memory m (section5_boolean_values C.gates (List.ofFn x))
  have hinit : Fin.append x (fun _ : Fin (C.size+r) => false) =
      section5_boolean_memory m (List.ofFn x) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [section5_boolean_memory, List.getD_eq_getElem?_getD]
    · have h : (List.ofFn x).length ≤ (Fin.natAdd n i).val := by simp
      simp [section5_boolean_memory,List.getD_eq_default _ _ h]
  have hblank : ∀ i, y (dst i) = false := by
    intro i
    change (section5_boolean_values C.gates (List.ofFn x)).getD (n+C.size+i) false = false
    apply List.getD_eq_default
    simp [values_length,BoolCircuit.size]
  refine ⟨updateOn dst y (section5_affine_bit src (fun _ => false) y), ?_, ?_, ?_⟩
  · rw [sequential_action,hinit,haAct _ (List.length_ofFn),hcAct _ hblank]
  · intro i
    have H : i.castAdd (C.size+r) ∉ Set.range dst := by
      rintro ⟨j,hj⟩
      have hh := congrArg Fin.val hj
      change n+C.size+j = i.val at hh
      omega
    rw [updateOn_apply_not_mem _ _ _ H]
    change (section5_boolean_values C.gates (List.ofFn x)).getD i.val false = _
    rw [values_prefix _ _ _ (by simp)]
    simp [List.getD_eq_getElem?_getD]
  · intro j
    rw [updateOn_apply_emb]
    rfl

open HKOT23

private theorem basis_entry {q : ℕ} (U : Matrix (Qubits q) (Qubits q) ℂ)
    (x z : Qubits q) :
    act U (ket x) = ket z → U z x = 1 := by
  intro H
  have H' := congrArg (fun v : EuclideanSpace ℂ (Qubits q) => v z) H
  simpa [act, Matrix.mulVec, dotProduct, ket, PiLp.single_apply] using H'


open Classical in
theorem solution
    (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ C ≤ C' ∧ ∃ k' : ℕ, k ≤ k' ∧
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∀ (m : ℕ) (P : PureTomography b m) (h : ℕ)
        (seed : Qubits P.seedBits ≃ (Fin m → Qubits h))
        (V : Qubits h → Matrix.unitaryGroup (Fin (2^b)) ℂ)
        (L h₀ : ℕ) (loc : Fin m → Fin L → Fin h₀ ↪ Fin P.seedBits)
        (num : Qubits h₀ → Section5IntegerMatrix (2^b)),
        (m : ℝ) ≤ C*(2:ℝ)^b/τ →
        (∃ hbatch : ℕ, m = 2^hbatch) →
        (L:ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ)) →
        (2:ℝ)^h₀ ≤ C*(b+1)^k →
        (∀ w, (num w).Bounded 5) →
        (∀ r j, (V (seed r j)).val = ((5:ℂ)^L)⁻¹ •
          ((List.ofFn (fun t : Fin L => num (r ∘ loc j t))).foldl
            (fun A B => B.mul A) (Section5IntegerMatrix.one (2^b))).toRational.toComplex) →
        ∃ (workspace width fractionalBits : ℕ) (post : Circuit gatesRev (P.seedBits+m*b+workspace))
          (realWires imagWires : Qubits b → Fin width ↪ Fin (P.seedBits+m*b+workspace)),
          let Q : PureTomography b m :=
            ⟨P.seedBits, P.basisCircuit, P.selectionAncillas, P.selection, workspace,
              post, width, fractionalBits, realWires, imagWires⟩
          (Q.post.size : ℝ) ≤ C'*((2:ℝ)^b/τ)^k' ∧
          (Q.width : ℝ)+(Q.fractionalBits : ℝ) ≤ C'*(1+Real.log ((2:ℝ)^b/τ))^k' ∧
          let d : ℕ := 2^b
          let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
          let Z := Qubits (P.seedBits+m*b+workspace)
          let r0 := Real.sqrt τ/2000
          ∃ (kpow : ℕ) (A : Z → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
            (jmax : Z → Fin d) (valid : Z → Prop)
            (R : Matrix.unitaryGroup (Fin d) ℂ → Fin d → Matrix (Fin d) (Fin d) ℂ),
            400*(d:ℝ)/Real.sqrt τ ≤ (2:ℝ)^(kpow+1) ∧
            (∀ z, valid z → IsSelfAdjoint (A z) ∧
              (∀ i, ‖((A z)^(kpow+1)) (section5_coordinate_ket i)‖ ≤
                ‖((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖) ∧
              ‖F (Q.rawEstimate z) - ((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖ ≤
                (Real.sqrt τ/48) * ‖((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖) ∧
            (∀ V j, ‖R V j - columnProjector V.val j‖ ≤ r0/((d:ℝ)+1)) ∧
            ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
              let B := Matrix.vecMulVec (F u).ofLp (star (F u).ofLp)
              let rounded (x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d) :=
                (((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t).1 (x t).2) - 1
              MeasurableSet {x | 2*r0 < ‖B - rounded x‖} ∧
              ∀ r : Qubits P.seedBits, ∀ x : Fin m → Qubits b,
                ∃ z : Z, valid z ∧ Complex.normSq (Q.post.unitary z (Q.input r x)) = 1 ∧
                  ‖A z - rankOne ℂ (F u) (F u)‖ =
                    ‖B - rounded (fun j => (V (seed r j),bitsEquivFin b (x j)))‖ := by
  obtain ⟨C',hC',hle,k',hk',build⟩ := HKOT23.rounded_batch_boolean_program C hC k
  refine ⟨C',hC',hle,k',hk',?_⟩
  intro b hb τ hτ hτ' m P h seed V L h₀ loc num hm hpow hL hh₀ hnum hV
  obtain ⟨width,f,outCount,c,real,imag,hc,hgate,hwidth,kpow,A,jmax,R,hp,ha,hR,hstat⟩ :=
    build b hb τ hτ hτ' m P h seed V L h₀ loc num hm hpow hL hh₀ hnum hV
  obtain ⟨post,out,hsize,hact⟩ := compile_retaining_input c hc
  let ws := c.size+outCount
  let realWires (i : Qubits b) := (real i).trans out
  let imagWires (i : Qubits b) := (imag i).trans out
  let Q : PureTomography b m := ⟨P.seedBits,P.basisCircuit,P.selectionAncillas,P.selection,
    ws,post,width,f,realWires,imagWires⟩
  let Y := Qubits (P.seedBits+m*b)
  let Z := Qubits (P.seedBits+m*b+ws)
  let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
  let read (z : Z) : Y := z ∘ Fin.castAddEmb ws
  let est (y : Y) := F (WithLp.toLp 2 (fun i : Qubits b =>
    (fpVal width f (c.eval y ∘ real i) : ℂ) +
      Complex.I * (fpVal width f (c.eval y ∘ imag i) : ℂ)))
  let valid (z : Z) := F (Q.rawEstimate z) = est (read z)
  have hgate' : (post.size : ℝ) ≤ C'*((2:ℝ)^b/τ)^k' :=
    (by exact_mod_cast hsize : (post.size:ℝ) ≤ ((3*c.size+2*outCount:ℕ):ℝ)).trans hgate
  refine ⟨ws,width,f,post,realWires,imagWires,hgate',hwidth,
    kpow,A ∘ read,jmax ∘ read,valid,R,hp,?_,hR,?_⟩
  · intro z hz
    obtain ⟨hself,hmax,heq⟩ := ha (read z)
    refine ⟨hself,hmax,?_⟩
    change ‖F (Q.rawEstimate z) - ((A (read z))^(kpow+1))
      (section5_coordinate_ket (jmax (read z)))‖ ≤ _
    rw [show F (Q.rawEstimate z) = est (read z) from hz,show est (read z) = _ from heq,
      sub_self,norm_zero]
    positivity
  · intro u hu
    obtain ⟨hMeas,hTranscript⟩ := hstat u hu
    refine ⟨hMeas,?_⟩
    intro r x
    let y : Y := Fin.append r (PureTomography.flatSamples x)
    obtain ⟨z,hz,hret,hout⟩ := hact y
    have Hread : read z = y := funext hret
    have hvalid : valid z := by
      change F (Q.rawEstimate z) = est (read z)
      rw [Hread]
      congr 1
      unfold PureTomography.rawEstimate
      congr 1
      funext i
      have hr : z ∘ realWires i = c.eval y ∘ real i := funext (fun j => hout (real i j))
      have hi : z ∘ imagWires i = c.eval y ∘ imag i := funext (fun j => hout (imag i j))
      change ((fpVal width f (z ∘ realWires i) : ℝ) : ℂ) +
          Complex.I * (fpVal width f (z ∘ imagWires i) : ℝ) = _
      rw [hr,hi]
    refine ⟨z,hvalid,?_,?_⟩
    · change Complex.normSq (post.unitary z (Fin.append y (fun _ : Fin ws => false))) = 1
      rw [basis_entry _ _ _ hz,Complex.normSq_one]
    · change ‖A (read z) - rankOne ℂ (F u) (F u)‖ = _
      rw [Hread]
      exact hTranscript r x
