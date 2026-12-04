-- Prove2me | Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T18:25:42.665763+00:00
-- url     : https://prove2.me/theorems/f7b8ce3c-b411-5cff-b1cd-73d76733fa42
-- title:
--   Finite Diagonal Double Cosets
-- statement:
--   Definitions and structural lemmas for Finite Diagonal Double Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
namespace GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
abbrev cj {G : Type} [Group G] (L : Subgroup G) (x : G) : Subgroup G :=
  L.map (MulAut.conj x).toMonoidHom
abbrev dg : H →* H × H := (MonoidHom.id H).prod (MonoidHom.id H)
noncomputable def wt (Z L C : Subgroup H) (y : H × H) : ℕ :=
  ((Z ⊓ cj L y.1) ⊓ cj L y.2).relIndex C
section Classes
variable {Z L : Subgroup H} {Δ M : Subgroup (H × H)}
variable (Z L Δ M) in

noncomputable def proj (Q : DoubleCoset.Quotient (Δ : Set (H × H)) (M : Set (H × H))) :
    DoubleCoset.Quotient (Z : Set H) (L : Set H) :=
  DoubleCoset.mk Z L (Quotient.out Q).1
variable (Z L Δ M) in

noncomputable def lift (q : DoubleCoset.Quotient (Z : Set H) (L : Set H)) (p : H ⧸ L) :
    DoubleCoset.Quotient (Δ : Set (H × H)) (M : Set (H × H)) :=
  DoubleCoset.mk Δ M (Quotient.out q, p.out)
end Classes
end GlobalTheory.CompanionTheory.OrbitCount


