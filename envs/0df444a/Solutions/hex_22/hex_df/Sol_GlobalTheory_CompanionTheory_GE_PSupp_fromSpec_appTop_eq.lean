-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.PSupp.fromSpec_appTop_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:55:25.691493+00:00
-- url     : https://prove2.me/submissions/a2922134-b457-4c8d-a2b6-bb063bf63f94

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_ff.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSectionsStatement
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_6e.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemOfBadSetClosedFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PSupp
theorem solution {X : Scheme.{0}} {V : X.Opens} (hV : IsAffineOpen V) :
    hV.fromSpec.appTop = X.presheaf.map (homOfLE le_top).op ≫ (Scheme.ΓSpecIso Γ(X, V)).inv := by
  have h := hV.fromSpec_app_of_le ⊤ le_top
  have e : ∀ i : (⊤ : (Spec Γ(X, V)).Opens) ⟶ ⊤, (Spec Γ(X, V)).presheaf.map i.op = 𝟙 _ := fun i => by
    rw [Subsingleton.elim i (𝟙 _)]
    simp
  refine h.trans ?_
  erw [e, Category.comp_id]
  rfl
