-- Prove2me | solution 1 for Formalism.L2.Geo.Def.G1.frameOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:50:45.037116+00:00
-- url     : https://prove2.me/submissions/3fc99d80-5546-448b-93d1-7b4574ce18d5

import Definitions.hex_14.hex_af.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_GlobLatUnimod
import Definitions.hex_37.hex_81.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_SingleFacts
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_be.hex_63.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ExistsFrameOfSig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Matrix NumberField IsDedekindDomain Formalism.UG Formalism.BasicNotions Formalism.HN
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Def Formalism.L2.Geo.Def.G1
namespace Formalism.L2.Geo.Def.G1
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (h : ∃ Y : Matrix ι ι ℂ, IsUnit Y.det ∧ (Y⁻¹).conjTranspose * Y⁻¹ = M) :
    IsUnit (frameOf M).det ∧ ((frameOf M)⁻¹).conjTranspose * (frameOf M)⁻¹ = M := by
  rw [frameOf, dif_pos h]
  exact h.choose_spec
end Formalism.L2.Geo.Def.G1
