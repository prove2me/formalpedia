-- Prove2me | solution 1 for Besicovitch.existsUnique_endpointCertificate_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:23.774459+00:00
-- url     : https://prove2.me/submissions/918e3b34-71d3-42b8-8049-fd1b72125d46

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Theorems.hex_e2.hex_8f.Thm_Besicovitch_endpointCertificateMap_contracting
public import Theorems.hex_ae.hex_8a.Thm_Besicovitch_endpointCertificateMap_eq_update
public import Theorems.hex_2c.hex_54.Thm_Besicovitch_endpointCertificatePreconditioner_injective
public import Theorems.hex_93.hex_33.Thm_Besicovitch_existsUnique_zero_of_contracting_preconditioner


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    ∃! x, x ∈ endpointCertificateBox ∧ endpointCertificateSystem x = 0 := by
  refine existsUnique_zero_of_contracting_preconditioner
    (K := (1 / 10 ^ 9 : ℝ≥0)) ⟨0, by simp [endpointCertificateBox]⟩
      Metric.isClosed_closedBall.isComplete endpointCertificateMap_mapsTo ?_
      (fun x _ ↦ endpointCertificateMap_eq_update x)
      endpointCertificatePreconditioner_injective
  simpa only using endpointCertificateMap_contracting
end Besicovitch
