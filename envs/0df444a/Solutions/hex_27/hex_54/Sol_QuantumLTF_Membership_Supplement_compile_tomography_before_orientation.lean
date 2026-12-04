-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.compile_tomography_before_orientation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-04T11:46:49.637658+00:00
-- url     : https://prove2.me/submissions/4f16dc56-f219-4b72-b311-061e630712d1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_b2.hex_b3.Def_QuantumLTF_Membership_Supplement_IsStateOnSpan
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Definitions.hex_e2.hex_b0.Def_QuantumLTF_Membership_Supplement_padDensity
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed

import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

import Definitions.hex_a0.hex_b3.Def_Section5Verified_Section5OrientationAmplification
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
import Definitions.hex_f1.hex_a6.Def_Section5Verified_Section5MixedQEXMeasurement
import Theorems.hex_63.hex_59.Thm_QuantumLTF_Membership_Supplement_compile_allocated_tomography_layout
import Theorems.hex_79.hex_8f.Thm_QuantumLTF_Membership_Supplement_tomography_small_register_budget
open Matrix QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement

open Section5OrientationLayout
open Classical in
theorem solution
    (engine : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∃ m : ℕ, ∃ P : HKOT23.PureTomography b m,
        P.HasSelectionSemantics ∧
        (m : ℝ) ≤ C*(2:ℝ)^b/τ ∧
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) ∧
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ))) ∧
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) ∧
        (P.post.size : ℝ) ≤ C*((2:ℝ)^b/τ)^k ∧
        (P.width : ℝ)+(P.fractionalBits : ℝ) ≤ C*(1+Real.log ((2:ℝ)^b/τ))^k ∧
        ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
          1-((2:ℝ)^b)⁻¹^100 ≤ P.success u τ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ K' : ℕ,
      ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ K : ℕ, C * n / ε ^ 2 ≤ K → ∀ q : ℕ, c * (n : ℝ) ^ 2 / ε ^ 2 ≤ 2 ^ q →
      ∀ s : ℕ, n ≤ 2 ^ s →
        ∃ (e : ℕ) (cq : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) (K * s + e))
          (a b m : ℕ) (P : HKOT23.PureTomography b m) (ι : Fin n ↪ Qubits b)
          (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Qubits b)),
          Uncontrolled cq ∧ ForwardOnly cq ∧ cq.queryCount 0 ≤ 3 ∧
          (cq.gateCount : ℝ) ≤ C' * (n / ε ^ 2) * (1 + Real.log (1 / ε)) * Real.log n ^ K' ∧
          (2:ℝ)^40 * (n:ℝ)^2 ≤ (2:ℝ)^q ∧
          ∀ oc : Circuit gatesRev (width n q a),
          oc.size ≤ (128*(n+a+34)^4+1)*3+3+19*(a+2)*n →
            ∃ (pp : Circuit gatesRev (K*s+e)) (ℓo fo : ℕ) (ov : Fin n → Fin ℓo ↪ Fin (K*s+e)),
            (pp.size : ℝ) ≤ C' * (n / ε) ^ K' ∧
            ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
              ‖u w‖ = 1 ∧ (∀ i, u w (ι i) = (w i : ℂ)) ∧ 11/12 ≤ P.success (u w) (ε^2/1152) ∧
              (pp.unitary * cq.unitary (fun _ => U)) ∈ Matrix.unitaryGroup (Qubits (K*s+e)) ℂ ∧
              let T := Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace)
              let p : T → ℝ := fun t =>
                (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
                (∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ (u w).ofLp) (t.2.1 j))) *
                Complex.normSq (P.post.unitary t.2.2 (P.input t.1 t.2.1))
              ∃ (x : T → Fin n → Qubits (a+1))
                (σ : Matrix (DataWire n a → Bool) (DataWire n a → Bool) ℂ),
                (∀ t, estimateVector P.fractionalBits (x t) =
                  let r := (WithLp.toLp 2 fun i : Fin n => readFp (P.realWires (ι i)) P.fractionalBits t.2.2 :
                    EuclideanSpace ℝ (Fin n))
                  let im := (WithLp.toLp 2 fun i : Fin n => readFp (P.imagWires (ι i)) P.fractionalBits t.2.2 :
                    EuclideanSpace ℝ (Fin n))
                  if ‖im‖ ≤ ‖r‖ then r else im) ∧
                (∀ d, (σ d d).re = ∑ t, if d = estimateBits (x t) then p t else 0) ∧
                ∀ E : EuclideanSpace ℝ (Fin n) → Prop,
                  probMixed (pp.unitary * cq.unitary (fun _ => U)) (padDensity e (dirTensorPow s K w))
                    (fun z => E (WithLp.toLp 2 fun i => readFp (ov i) fo z)) =
                  probMixed oc.unitary (section5_mixed_qex_density (split n q a) σ w)
                    (fun z => E (readout P.fractionalBits z)) := by
  classical
  obtain ⟨C,hC,k,hengine⟩ := engine
  obtain ⟨C',hC',K',hlayout⟩ := compile_allocated_tomography_layout C hC k
  refine ⟨2304*C,(2:ℝ)^40,by positivity,by positivity,C',hC',K',?_⟩
  intro n hn ε hε hε' K hK q hq s hs
  obtain ⟨hb,hbs,hbn,hb2,hτ,hτ',hbudget,hconfidence⟩ :=
    tomography_small_register_budget n s K hn hs ε C hε hε' hC hK
  let b := Nat.clog 2 n
  let τ := ε^2/1152
  obtain ⟨m,P,hsem,hm,hseed,hbasis,hselect,hpost,hbits,hprob⟩ := hengine b hb τ hτ hτ'
  have hmK : m ≤ K := by exact_mod_cast hm.trans hbudget
  have hsquare : ε^2 ≤ 1 := by nlinarith
  have hgrid : (2:ℝ)^40*(n:ℝ)^2 ≤ (2:ℝ)^q := by
    refine le_trans ?_ hq
    apply (le_div_iff₀ (by positivity : 0 < ε^2)).mpr
    simpa using mul_le_mul_of_nonneg_left hsquare
      (by positivity : 0 ≤ (2:ℝ)^40*(n:ℝ)^2)
  have hsuccess (u : EuclideanSpace ℂ (Qubits b)) (hu : ‖u‖=1) :
      11/12 ≤ P.success u τ := hconfidence.trans (hprob u hu)
  obtain ⟨e,cq,a,ι,u,hunc,hfwd,hqueries,hsize,hout⟩ :=
    hlayout n hn ε hε hε' K q s hs hgrid m P hmK hsem hm hseed hbasis hselect hpost hbits hsuccess
  exact ⟨e,cq,a,b,m,P,ι,u,hunc,hfwd,hqueries,hsize,hgrid,hout⟩
