-- Prove2me | Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T22:38:27.157245+00:00
-- url     : https://prove2.me/theorems/768fb5ea-f8b4-5383-9a15-959c52f046c5
-- title:
--   Pull Aw Chains Bijective
-- statement:
--   Definitions and structural lemmas for Pull Aw Chains Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullAwChainsBijective.lean

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_2b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelwiseEquivalenceIsEquivalence
import Definitions.hex_3f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBisimplicialShuffleOperatorsStatement
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCompShuffleHomotopicIdStatement
import Definitions.hex_b4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyHomotopyFormula
import Definitions.hex_2f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BisimplicialAlexanderWhitneyHomotopyEquivStatement
import Definitions.hex_2f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EilenbergZilberHomotopyEquivalence
import Theorems.hex_1d.hex_bd.Thm_GlobalTheory_T_alexanderWhitney_comp_shuffle_homotopic_id
import Theorems.hex_55.hex_33.Thm_GlobalTheory_T_alexander_whitney_homotopy_formula
import Theorems.hex_a3.hex_6f.Thm_GlobalTheory_T_bisimplicialAlexanderWhitney_homotopyEquiv
import Theorems.hex_dc.hex_fc.Thm_GlobalTheory_T_eilenberg_zilber_homotopy_equivalence
import Theorems.hex_9e.hex_8d.Thm_GlobalTheory_T_exists_bisimplicial_shuffle_operators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite AlgebraicTopology
namespace GlobalTheory.EZ
universe u v
theorem ez_nat {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]
    (Y : SimplicialObject (SimplicialObject C)) :
    ∃ e : HomotopyEquiv (diagCx Y) (tot Y), ∀ n : ℕ, e.hom.f n = awF Y n := by
  obtain ⟨G, h0, hG⟩ := GlobalTheory.T.exists_bisimplicial_shuffle_operators
  obtain ⟨H, hH⟩ := GlobalTheory.T.alexanderWhitney_comp_shuffle_homotopic_id G h0 hG
  obtain ⟨K, hK⟩ := GlobalTheory.T.alexander_whitney_homotopy_formula G h0 hG
  exact GlobalTheory.T.bisimplicialAlexanderWhitney_homotopyEquiv Y G H K h0 hG hH hK
variable (R : Type) [CommRing R]
theorem ez (X : SimplicialObject GlobalTheory.EtC.Spc) :
    ∃ e : HomotopyEquiv ((GlobalTheory.EtC.chains R).obj (GlobalTheory.EtC.bidiag.obj X)) (totChains R X),
      ∀ n : ℕ, e.hom.f (-(n : ℤ)) = awZ R X n :=
  GlobalTheory.T.eilenberg_zilber_homotopy_equivalence R X (ez_nat _)
def ezEquiv (X : SimplicialObject GlobalTheory.EtC.Spc) :
    HomotopyEquiv ((GlobalTheory.EtC.chains R).obj (GlobalTheory.EtC.bidiag.obj X)) (totChains R X) := (ez R X).choose
def awChains (X : SimplicialObject GlobalTheory.EtC.Spc) : (GlobalTheory.EtC.chains R).obj (GlobalTheory.EtC.bidiag.obj X) ⟶ totChains R X :=
  (ezEquiv R X).hom
end GlobalTheory.EZ


