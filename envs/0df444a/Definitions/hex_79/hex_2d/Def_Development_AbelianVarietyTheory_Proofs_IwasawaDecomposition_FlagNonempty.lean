-- Prove2me | Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:37:34.669032+00:00
-- url     : https://prove2.me/theorems/792d71a1-af02-57be-b078-8d5570ebc0d6
-- title:
--   Flag Nonempty
-- statement:
--   Definitions and structural lemmas for Flag Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagNonempty.lean

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_86.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicPackageStatement
import Definitions.hex_6a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnifStatement
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_AHWeil_dim_eq
import Theorems.hex_3f.hex_f0.Thm_GlobalTheory_KeyPow_IsKeyPow_dim_eq
import Theorems.hex_e1.hex_03.Thm_GlobalTheory_LocLift_dim_eq
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_SemiAbTorsionCount_dim_eq
import Theorems.hex_2d.hex_e1.Thm_GlobalTheory_ShFam_CmDim_cm_dim
import Theorems.hex_00.hex_00.Thm_GlobalTheory_UU_PreU_dim_eq
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_ZH_FormCount_dim_eq
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam
namespace GlobalTheory.ShFam.KitEx
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
def kitOf (s : FinalTheorems S κ) (L : CmList A) (C : CxSt D.what₂.LL)
    {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}
    (Φ : s.Flag) (key : KeySec s.Xo κ.c) (pad : PadPkg D N j s.Comp jC ng) : Kit s L C jC ng where
  Φ := Φ
  dim_eq := (CmDim.cm_dim D A).2.2 N j S κ s Φ
  key := key
  B := GlobalTheory.TrueCx.invariantB _ _ (GlobalTheory.TrueCx.first_index_eq_of_unfolded _ s.isUnf S.p_eq) _
  fl := 1
  Mb := fun _ _ _ _ => ⟨0, 1, fun σ => C.fsMet _ σ 0 (k := Empty) Empty.elim, 0, 0⟩
  pad := { pad with levIn := κ.inK }
  levIn := fun _ => Iff.rfl
end GlobalTheory.ShFam.KitEx


