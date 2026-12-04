-- Prove2me | Definitions.hex_81.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceLevelIffLatticeStable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceLevelIffLatticeStable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:30:57.819336+00:00
-- url     : https://prove2.me/theorems/81486b7a-739e-5325-bb3e-45e71cb91e6e
-- title:
--   Principal Congruence Level Iff Lattice Stable
-- statement:
--   Definitions and structural lemmas for Principal Congruence Level Iff Lattice Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalCongruenceLevelIffLatticeStable.lean

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
namespace GlobalTheory.TwLat.Lv
open IsDedekindDomain.HeightOneSpectrum
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {K : GlobalTheory.UnitLemma.UQ}
  (e : K.E ≃+* w.adicCompletion E) {B : GlobalTheory.UnitLemma.InvAlg K} {m : ℕ} (b : Module.Basis (Fin m) K.E B.A)
def col (Z : Matrix (Fin m) (Fin m) (w.adicCompletion E)) (j : Fin m) : B.A := ∑ i, e.symm (Z i j) • b i
end GlobalTheory.TwLat.Lv
namespace GlobalTheory.TwLat.Lv
open IsDedekindDomain.HeightOneSpectrum
end GlobalTheory.TwLat.Lv


