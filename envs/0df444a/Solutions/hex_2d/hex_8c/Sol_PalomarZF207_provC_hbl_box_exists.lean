-- Prove2me | solution 1 for PalomarZF207.provC_hbl_box_exists
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-27T18:46:38.503393+00:00
-- url     : https://prove2.me/submissions/a6088c6a-53ae-4d89-9560-bbc2a6ec6848
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate
import Theorems.hex_cb.hex_8e.Thm_PalomarZF207_provC_fol_and_gate_sent
import Theorems.hex_3e.hex_da.Thm_PalomarZF207_gate_model_absorption
import Theorems.hex_07.hex_4d.Thm_PalomarZF207_arith_provC_equiv
import Theorems.hex_56.hex_87.Thm_PalomarZF207_provC_sigma1_complete
import Theorems.hex_74.hex_35.Thm_PalomarZF207_provC_box_diag

open PalomarZF207
open PalomarZF207ChiGate

theorem solution :
    ∃ Box : Formula → Formula,
      (∀ φ, Closed φ → Closed (Box φ)) ∧
      (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ s : Nat → V, eval E (Box .bot) s ↔ PalomarZF207Internal.InternalProvC1 E) ∧
      (∀ φ, Closed φ → Provable φ → Provable (Box φ)) ∧
      (∀ φ ψ, Closed φ → Closed ψ → Provable (.imp (Box (.imp φ ψ)) (.imp (Box φ) (Box ψ)))) ∧
      (∀ φ, Closed φ → Provable (.imp (Box φ) (Box (Box φ)))) ∧
      (∃ G, Closed G ∧ Provable (sourceIff G (Neg (Box G)))) := by
  refine ⟨provCBox, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ _
    exact arith_provC_equiv.1 φ
  · intro V E hNE hM s
    rw [provCBox, arith_provC_equiv.2.1 V E hNE hM (chi0 (kappa .bot)) s]
    constructor
    · intro hbot
      have hmp := arith_provC_equiv.2.2.2 V E hNE hM (chi0 (kappa .bot)) 1
        (arith_provC_equiv.2.2.1 V E hNE hM _ gate_model_absorption.2.1) hbot
      rcases hmp with ⟨one, hone, len, f, last, hd, hsucc, hat⟩
      exact ⟨len, f, last, one, hd, hsucc, hone, hat⟩
    · rintro ⟨len, f, last, one, hd, hsucc, hone, hat⟩
      exact arith_provC_equiv.2.2.2 V E hNE hM 1 (chi0 (kappa .bot))
        (arith_provC_equiv.2.2.1 V E hNE hM _ (provC_fol_and_gate_sent.1 (chi0 (kappa .bot))))
        ⟨one, hone, len, f, last, hd, hsucc, hat⟩
  · intro φ hClosed hProv
    apply provC_box_diag.1 (provCBox φ) (arith_provC_equiv.1 φ)
    intro V E hNE hM s
    rw [provCBox, arith_provC_equiv.2.1 V E hNE hM (chi0 (kappa φ)) s]
    exact arith_provC_equiv.2.2.1 V E hNE hM _ (gate_model_absorption.1 φ hClosed hProv)
  · intro φ ψ hφ hψ
    apply provC_box_diag.1 (.imp (provCBox (.imp φ ψ)) (.imp (provCBox φ) (provCBox ψ)))
      ⟨arith_provC_equiv.1 (.imp φ ψ), arith_provC_equiv.1 φ, arith_provC_equiv.1 ψ⟩
    intro V E hNE hM s hImp hPhi
    rw [provCBox, arith_provC_equiv.2.1 V E hNE hM (chi0 (kappa (.imp φ ψ))) s] at hImp
    rw [provCBox, arith_provC_equiv.2.1 V E hNE hM (chi0 (kappa φ)) s] at hPhi
    rw [provCBox, arith_provC_equiv.2.1 V E hNE hM (chi0 (kappa ψ)) s]
    have hK := arith_provC_equiv.2.2.1 V E hNE hM _ (gate_model_absorption.2.2 φ ψ hφ hψ)
    have hStep1 := arith_provC_equiv.2.2.2 V E hNE hM _ _ hK hImp
    exact arith_provC_equiv.2.2.2 V E hNE hM _ _ hStep1 hPhi
  · intro φ _
    apply provC_box_diag.1 (.imp (provCBox φ) (provCBox (provCBox φ)))
      ⟨arith_provC_equiv.1 φ, arith_provC_equiv.1 (provCBox φ)⟩
    intro V E hNE hM s hPhi
    rw [provCBox, arith_provC_equiv.2.1 V E hNE hM (chi0 (kappa φ)) s] at hPhi
    rw [provCBox, arith_provC_equiv.2.1 V E hNE hM (chi0 (kappa (provCBox φ))) s]
    exact provC_sigma1_complete V E hNE hM (chi0 (kappa φ)) hPhi
  · exact provC_box_diag.2
