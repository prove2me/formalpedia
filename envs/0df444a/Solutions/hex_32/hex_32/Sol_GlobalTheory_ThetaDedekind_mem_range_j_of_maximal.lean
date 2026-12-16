-- Prove2me | solution 1 for GlobalTheory.ThetaDedekind.mem_range_j_of_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:37:38.869753+00:00
-- url     : https://prove2.me/submissions/d190ec1e-a5fd-454b-9383-1a5bd0fae167

import Mathlib
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFibrewiseNonvanishingThetaSectionOfSmoothMode
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionIsDomainAndIsIntegrallyClosed
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_bc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushforwardPolarisationBundleInvertibleOnModel
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfDensePartOfIsIntegral
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_d6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroEssFiniteTypeStalk
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_80.hex_66.Thm_GlobalTheory_genericPart_dense_proOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CategoryTheory Limits IsLocalRing
open GlobalTheory GlobalTheory.ThetaDedekind
open GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.ThetaNormal
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.ThetaDedekind
theorem _root_.solution (hβ : IsDedFrac β) (Z : Model Xo c β) (P : Z.X) (hP : ∀ q : Z.X, q ⤳ P → q = P) :
    P ∈ Set.range Z.j := by
  obtain ⟨⟨_, _⟩, _, hfr⟩ := hβ
  letI : Algebra O c.F := β.toAlgebra
  obtain ⟨_, _, -, -, hfl, hdom, -⟩ :=
    GlobalTheory.genericPart_dense_proOpen O c.F Z.X (Xo.XF c) Z.s Z.jQ Z.flat Z.proj Z.jQ_open Z.jQ_dense
  haveI : IsNoetherian Z.X := {}
  haveI : GlobalTheory.IsNormalScheme Z.X := GlobalTheory.IsNormalScheme.of_pred Z.normal
  haveI : Flat Z.j := hfl
  haveI : IsDominant Z.j := hdom
  have hC := irreducibleComponent_mem_irreducibleComponents P
  have hCo : IsOpen (irreducibleComponent P) := GlobalTheory.IsNormalScheme.isOpen_of_mem_irreducibleComponents hC
  have hg := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hC)
  have hgP : hC.1.genericPoint = P := hP _ (hg.specializes mem_irreducibleComponent)
  obtain ⟨w, hwC, ⟨v, rfl⟩⟩ := (Scheme.Hom.denseRange Z.j).inter_open_nonempty _ hCo ⟨P, mem_irreducibleComponent⟩
  have hPw : P ⤳ Z.j v := hgP ▸ hg.specializes hwC
  obtain ⟨w', -, h₂⟩ := Flat.generalizingMap Z.j hPw
  exact ⟨w', h₂⟩
end GlobalTheory.ThetaDedekind
