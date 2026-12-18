-- Prove2me | solution 1 for AdvFaultPCP.claim_5_9
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T23:05:10.161385+00:00
-- url     : https://prove2.me/submissions/cc59f11c-5a68-4b82-b9bc-6ca0c94174f5

import Mathlib
import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
import Definitions.hex_13.hex_45.Def_AdvFaultPCP_AlphabetSim

set_option autoImplicit false

open AdvFaultPCP Circuit

namespace AdvFaultPCP.C59

/-- The input labels of the one-dit circuit. -/
lemma push_unit (y : Unit → ZMod 2) : push (fun i : Unit => i) y = y := by
  funext j
  unfold push
  rw [dif_pos (⟨j, rfl⟩ : ∃ i : Unit, i = j)]

/-- The one-dit identity circuit of time `0`. -/
def Rt0 : Circuit (ZMod 2) Unit := ⟨0, fun _ => Finset.univ, fun _ s => s⟩

/-- A circuit of time `0` with no active dit. -/
def R0 : Circuit (ZMod 2) (Fin 1 × Unit) := ⟨0, fun _ => ∅, fun _ s => s⟩

/-- The encoding of the full code `⊤ ⊆ F^{Unit}`. -/
noncomputable def E0 : (Unit → ZMod 2) ≃ₗ[ZMod 2] (⊤ : Submodule (ZMod 2) (Unit → ZMod 2)) :=
  Submodule.topEquiv.symm

lemma out_Rt0 (Fa : Fault (ZMod 2) Unit) (y : Unit → ZMod 2) :
    Rt0.outF Fa (fun i => i) (fun i => i) y = y := by
  funext i
  simp only [outF, Rt0, runF, mask, Finset.mem_univ, if_true, push_unit]

lemma h58_inst : IsFTGadget Rt0 (fun i : Unit => i) (fun i : Unit => i)
    (perStep (atLeast 0) Rt0.T) (DCode.ofLinear E0 1) (DCode.ofLinear E0 1)
    {fun x : Unit → ZMod 2 => x} := by
  refine ⟨⟨fun _ _ h => h, ?_, fun _ _ h => h, ?_⟩, ?_, ?_⟩
  · ext q; simp [Rt0]
  · ext q; simp [Rt0]
  · intro x
    exact ⟨fun x => x, rfl, out_Rt0 _ _⟩
  · intro x y hdev Fa _
    rw [out_Rt0]
    simpa using hdev

end AdvFaultPCP.C59

open AdvFaultPCP.C59

theorem solution : ¬ (∀ {Fr Fq : Type} [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] [Algebra Fr Fq]
    (κ : ℕ) (hκ : 1 ≤ κ) (hq : Fintype.card Fq = Fintype.card Fr ^ κ)
    (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (hϕ : ∀ a : Fr, ϕ (Pi.single ⟨0, hκ⟩ a) = algebraMap Fr Fq a)
    {ι Kin Kout Nt : Type} [Fintype ι] [Fintype Kin] [Fintype Kout] [Fintype Nt] [DecidableEq Nt]
    (Cin Cout : Submodule Fq (ι → Fq)) (EncIn : (Kin → Fq) ≃ₗ[Fq] Cin)
    (EncOut : (Kout → Fq) ≃ₗ[Fq] Cout) (RbarR : (Kin → Fr) → (Kout → Fr))
    (RbarQ : (Kin → Fq) → (Kout → Fq))
    (hRbar : ∀ x, RbarQ (fun j => algebraMap Fr Fq (x j)) = fun j => algebraMap Fr Fq (RbarR x j))
    (Rt : Circuit Fq Nt) (ein eout : ι → Nt)
    (lamRun lamIn lamOut lamRunT lamInT lamOutT : ℝ) (hrun : 0 ≤ lamRun)
    (hRunT : lamRunT = 3 * (κ : ℝ) ^ 3 * lamRun) (hIn : lamIn ≤ lamInT)
    (hOut : (κ : ℝ) * lamOutT ≤ lamOut)
    (h58 : IsFTGadget Rt ein eout (perStep (atLeast lamRunT) Rt.T)
        (DCode.ofLinear EncIn lamInT) (DCode.ofLinear EncOut lamOutT) {RbarQ})
    (R : Circuit Fr (Fin κ × Nt)) (hsim : IsLiftSimulation ϕ Rt R),
    IsFTGadget R (fun p : ι × Fin κ => (p.2, ein p.1)) (fun p : ι × Fin κ => (p.2, eout p.1))
      (perStep (atLeast lamRun) R.T) (liftDCode ϕ EncIn lamIn) (liftDCode ϕ EncOut lamOut)
      {RbarR}) := by
  intro h
  have hϕ : ∀ a : ZMod 2, (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2))
      (Pi.single ⟨0, (le_rfl : (1 : ℕ) ≤ 1)⟩ a) = algebraMap (ZMod 2) (ZMod 2) a := by
    intro a
    simp
  have hsim : IsLiftSimulation (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2)) Rt0 R0 :=
    ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  have hFT := h (Fr := ZMod 2) (Fq := ZMod 2) 1 le_rfl (by simp)
    (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2)) hϕ (ι := Unit) (Kin := Unit) (Kout := Unit)
    (Nt := Unit) ⊤ ⊤ E0 E0 (fun x => x) (fun x => x) (fun x => rfl) Rt0 (fun i => i) (fun i => i)
    0 1 1 0 1 1 le_rfl (by norm_num) le_rfl (by norm_num) h58_inst R0 hsim
  have hran := hFT.1.2.1
  have hmem : ((0 : Fin 1), ()) ∈ Set.range (fun p : Unit × Fin 1 => (p.2, p.1)) :=
    ⟨((), 0), rfl⟩
  rw [hran] at hmem
  simp [R0] at hmem
