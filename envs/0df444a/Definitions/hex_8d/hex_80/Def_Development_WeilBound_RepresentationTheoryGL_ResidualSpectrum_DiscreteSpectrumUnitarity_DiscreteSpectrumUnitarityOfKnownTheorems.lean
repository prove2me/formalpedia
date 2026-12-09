-- Prove2me | Definitions.hex_8d.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_DiscreteSpectrumUnitarityOfKnownTheorems
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_DiscreteSpectrumUnitarityOfKnownTheorems
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T18:52:01.27927+00:00
-- url     : https://prove2.me/theorems/8d805755-4002-5ba8-a63f-9408a3ed53ea
-- title:
--   Discrete Spectrum Unitarity Of Known Theorems
-- statement:
--   Definitions and structural lemmas for Discrete Spectrum Unitarity Of Known Theorems, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/DiscreteSpectrumUnitarity/DiscreteSpectrumUnitarityOfKnownTheorems.lean

import Definitions.hex_54.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_BcSpeh
import Mathlib
import Definitions.hex_af.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__RegularAlgebraicPurity_b7c1bd28837ca047
import Definitions.hex_8d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalOfLocalLanglandsStatement
import Definitions.hex_54.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryOfLocalLanglandsStatement
import Definitions.hex_ee.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_UnitaryDualOfHyp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
noncomputable section
namespace PositivityTheory.Rg.Rs.Re
attribute [local instance] GlobalTheory.CuspRep.host_isCMField
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end PositivityTheory.Rg.Rs.Re
end


