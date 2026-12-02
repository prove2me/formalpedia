-- Prove2me | solution 1 for Besicovitch.endpointCertificatePreconditioner_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:28.329008+00:00
-- url     : https://prove2.me/submissions/c2eda77e-fa77-4543-949c-3bed18640032

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    Function.Injective endpointCertificatePreconditioner := by
  intro x y h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  change 68748375835 * x 0 + 4033169260133 * x 1 =
    68748375835 * y 0 + 4033169260133 * y 1 at h₀
  change 104924796527 * x 0 + 2365005784960 * x 1 =
    104924796527 * y 0 + 2365005784960 * y 1 at h₁
  funext i
  fin_cases i
  · change x 0 = y 0
    linarith [h₀, h₁]
  · change x 1 = y 1
    linarith [h₀, h₁]
end Besicovitch
