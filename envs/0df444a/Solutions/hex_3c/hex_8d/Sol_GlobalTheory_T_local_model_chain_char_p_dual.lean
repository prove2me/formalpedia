-- Prove2me | solution 1 for GlobalTheory.T.local_model_chain_char_p_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T02:15:50.179408+00:00
-- url     : https://prove2.me/submissions/6f133dca-7f66-49b1-9834-9ac7320ed511

import Mathlib
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharPDual
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_86.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharPDualStatement
import Theorems.hex_84.hex_21.Thm_GlobalTheory_ChainPts_KerOm_isEqLatPres_of_ptR
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} [Fact p.Prime] {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} (Z : GlobalTheory.LocM.Mdl Y i₀) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [CharP (ResidueField O) p] {B : GlobalTheory.Vert.Model O} (h : B.X ⟶ Z.X) {r : ℕ} (x : Fin r → Letter Dw) (oo : EPres B (𝓞 E)) (Q : B.X.Modules) (ρ : oo.E.V ⟶ Q) (hρ : oo.ψ.hom ≫ ρ = 0) (s : ∀ a : Fin Z.m, Fin r → Γ(oo.E.V, h ⁻¹ᵁ (Z.U a).1)) (hs : IsEqLat Z h x true oo.E s), oo.r = r → Epi ρ → (ShortComplex.mk oo.ψ.hom ρ hρ).Exact → PtR Z h x hs.2.2.1.frame ρ → IsEqLatPres Z h x true oo := by
  first | exact @GlobalTheory.ChainPts.KerOm.isEqLatPres_of_ptR | exact GlobalTheory.ChainPts.KerOm.isEqLatPres_of_ptR | (intros; apply GlobalTheory.ChainPts.KerOm.isEqLatPres_of_ptR <;> assumption)
end _root_.GlobalTheory.T
