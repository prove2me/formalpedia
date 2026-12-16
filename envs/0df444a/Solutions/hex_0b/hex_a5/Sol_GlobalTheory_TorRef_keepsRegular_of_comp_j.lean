-- Prove2me | solution 1 for GlobalTheory.TorRef.keepsRegular_of_comp_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:53:18.949306+00:00
-- url     : https://prove2.me/submissions/e5f0b1cc-be25-4bf0-9961-be78d82f5d0b

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeepsRegularCompatibleMap
import Theorems.hex_f7.hex_76.Thm_GlobalTheory_TorRef_isRegularFn_of_app_of_denseRange
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_e9.hex_34.Thm_GlobalTheory_Cartier_IsRegularFn_app_of_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_80.hex_66.Thm_GlobalTheory_genericPart_dense_proOpen
import Theorems.hex_69.hex_6e.Thm_ReciprocityTheory_PGsh_regular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef
open GlobalTheory.Cartier
namespace GlobalTheory.TorRef
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (l : Level H) (Xo : Moduli D l) (c : Coeff l) (X Z : GMod Xo c) (π : Z.X ⟶ X.X)
    (DX : GlobalTheory.EffCartierData X.X), Z.j ≫ π = X.j → DX.KeepsRegular π := by
  intro E _ _ _ H D l Xo c X Z π DX h i
  have hX := GlobalTheory.genericPart_dense_proOpen (𝓞 c.F) c.F X.X (Xo.XF c) X.s X.jQ X.flat X.proj X.jQ_open X.jQ_dense
  have hZ := GlobalTheory.genericPart_dense_proOpen (𝓞 c.F) c.F Z.X (Xo.XF c) Z.s Z.jQ Z.flat Z.proj Z.jQ_open Z.jQ_dense
  haveI hfl : Flat X.j := hX.2.2.2.2.1
  haveI hd : IsDominant Z.j := hZ.2.2.2.2.2.1
  have hreg := (DX.regular i).app_of_flat X.j
  rw [← h, Scheme.Hom.comp_app] at hreg
  exact isRegularFn_of_app_of_denseRange (fun z => (Z.normal z).1) Z.j Z.j.denseRange _ hreg
end GlobalTheory.TorRef
