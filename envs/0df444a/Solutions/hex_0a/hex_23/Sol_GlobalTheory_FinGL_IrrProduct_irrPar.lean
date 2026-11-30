-- Prove2me | solution 1 for GlobalTheory.FinGL.IrrProduct.irrPar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:53:46.6787+00:00
-- url     : https://prove2.me/submissions/80c86dcd-4ec1-4473-ab22-51075acd1b31

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDiagActEq
import Definitions.hex_7f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsSimpleModuleOfFinrankEnd
import Definitions.hex_e8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveKernelCoindIntertwiningMapStatement
import Definitions.hex_f0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCoindIntertwinerOfDoubleCosetStatement
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCosetStatement
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalLeviDatumPermBlocksMatchStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfNeZeroMapIsotypicSumOfCopiesStatement
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGLHomConjPermMatrixOfBlocksMatchStatement
import Definitions.hex_c8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroIntertwiningOfCommutingIsotypicFactoStatement
import Definitions.hex_8c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermOfBlockSizeBijectionStatement
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviGeneratedCommutingBlockGLStatement
import Definitions.hex_2b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfIrr
import Theorems.hex_39.hex_92.Thm_GlobalTheory_FinGL_IrrProduct_nontrivial_of_irr
import Theorems.hex_ca.hex_ed.Thm_GlobalTheory_FinGL_IrrProduct_isoGL_symm
import Theorems.hex_62.hex_65.Thm_GlobalTheory_FinGL_IrrProduct_isoGL_trans
import Theorems.hex_59.hex_d8.Thm_GlobalTheory_FinGL_IrrProduct_exists_perm_of_kernel
import Theorems.hex_95.hex_3a.Thm_GlobalTheory_FinGL_IrrProduct_parInd_irreducible
import Theorems.hex_23.hex_07.Thm_GlobalTheory_FinGL_IrrProduct_exists_twist
import Theorems.hex_ef.hex_e2.Thm_GlobalTheory_T_exists_injective_kernel_coind_intertwiningMap
import Theorems.hex_b1.hex_2f.Thm_GlobalTheory_T_exists_ne_zero_coindIntertwiner_of_doubleCoset
import Theorems.hex_0b.hex_b9.Thm_GlobalTheory_T_exists_perm_of_blockSize_bijection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.IrrProduct
variable {F : Type} [Field F] {r : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable [Finite F] {b b' : Fin r → ℕ} {σ : Representation ℂ (blockTri (κ := F) b) V}
  {σ' : Representation ℂ (blockTri (κ := F) b') V'}
  {d : ℕ → ℕ} {W : ℕ → Type} [∀ c, AddCommGroup (W c)] [∀ c, Module ℂ (W c)]
  {ρ : ∀ c, Representation ℂ (GL (Fin (d c)) F) (W c)}
  {d' : ℕ → ℕ} {W' : ℕ → Type} [∀ c, AddCommGroup (W' c)] [∀ c, Module ℂ (W' c)]
  {ρ' : ∀ c, Representation ℂ (GL (Fin (d' c)) F) (W' c)}
namespace GlobalTheory.FinGL.IrrProduct
theorem _root_.solution : IrrPar := by
  refine ⟨fun F _ _ r b V _ _ σ d W _ _ ρ h => parInd_irreducible h, ?_⟩
  intro F _ _ r b V _ _ σ d W _ _ ρ b' V' _ _ σ' d' W' _ _ ρ' h h'
  have hi := parInd_irreducible h
  have hi' := parInd_irreducible h'
  constructor
  · rintro ⟨e⟩
    obtain ⟨K, hKi, hK⟩ := GlobalTheory.T.exists_injective_kernel_coind_intertwiningMap _ _ _ V V' σ σ'
    have := nontrivial_of_irr hi
    have h0 : K e.toIntertwiningMap ≠ 0 := fun e0 => by
      have e1 := hKi (e0.trans (map_zero K).symm)
      obtain ⟨v, hv⟩ := exists_ne (0 : Representation.coindV (blockTri (κ := F) b).subtype σ)
      refine hv (e.toLinearEquiv.injective ?_)
      rw [map_zero]
      exact congrArg (fun f : Representation.IntertwiningMap (parInd b σ) (parInd b' σ') => f v) e1
    obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
    obtain ⟨w, -, -, -, hw⟩ := exists_perm_of_kernel h h' (hK _) hg
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, ⟨w i, rfl⟩, hw i⟩
    · rintro _ ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := w.surjective j
      exact ⟨_, ⟨i, rfl⟩, hw i⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨w, hρ, hw⟩ := GlobalTheory.T.exists_perm_of_blockSize_bijection r b b' (fun c c' => IsoGL (ρ c) (ρ' c'))
      (fun c hc => by
        obtain ⟨c', hc', e⟩ := h1 c hc
        refine ⟨c', ⟨hc', e⟩, fun c'' ⟨hc'', e'⟩ => ?_⟩
        by_contra hne
        exact h'.2.2 _ hc'' _ hc' hne (isoGL_trans (isoGL_symm e') e))
      (fun c' hc' => by
        obtain ⟨c, hc, e⟩ := h2 c' hc'
        refine ⟨c, ⟨hc, e⟩, fun c'' ⟨hc'', e'⟩ => ?_⟩
        by_contra hne
        exact h.2.2 _ hc'' _ hc hne (isoGL_trans e' (isoGL_symm e)))
      (fun c hc c' hc' e => (h.2.1 c hc).2.1.trans (e.1.symm.trans (h'.2.1 c' hc').2.1.symm))
    obtain ⟨T, hT, ht⟩ := exists_twist h h' hw hρ
    obtain ⟨Φ, hΦ⟩ := GlobalTheory.T.exists_ne_zero_coindIntertwiner_of_doubleCoset _ _ _ V V' σ σ' _ T hT ht
    exact ⟨Φ.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero Φ).resolve_right hΦ)⟩
end GlobalTheory.FinGL.IrrProduct
